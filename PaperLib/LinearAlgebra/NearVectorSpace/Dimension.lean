module

public import PaperLib.LinearAlgebra.NearVectorSpace.Basic
public import PaperLib.LinearAlgebra.NearVectorSpace.Decomposition
public import PaperLib.LinearAlgebra.NearVectorSpace.CoordinateSpace
public import PaperLib.LinearAlgebra.NearVectorSpace.Homomorphism
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Order.SupIndep
public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Scalar Linear Independence, Scalar Bases, Dimension, and Element Dimension

Dimension theory for left near-vector spaces over a scalar group under standard Lean axioms:

1. **Quasi-kernel spans and scalar linear independence**: finitely-supported `F`-combinations via
   `addAt`, singleton spans, `ScalarLinearIndependent`, `ScalarLinearIndepOn`, `IsScalarBasis`,
   unique coordinates `repr`, `directSum_isInternal_span`, and `isScalarBasis_finsupp_single`.
2. **Artin lifting and Zorn existence**: `ScalarLinearIndepOn.insert`,
   `ScalarLinearIndepOn.exists_maximal_extension`, and `exists_scalarBasis`.
3. **Steinitz exchange and cardinal invariance**: finite exchange, cardinal invariance
   (`IsScalarBasis.card_eq_of_isScalarBasis`), `nearDim`, equivalence invariance, monotonicity,
   `Subsingleton` characterization, coordinate dimensions, and `Module.rank` match.
4. **Element dimension and regular-decomposition additivity**: `elemDim`, single-element minimal
   decomposition (`exists_finset_quasiKernel_sum_span_directSum`), `elemDim_eq_nearDim_span`,
   `elemDim_coe`, and `elemDim_directSum_of_isRegularDecompFamily`.
5. **Nontrivial non-regular witness**: `nearDim = 2` and `elemDim ⟨1, 1⟩ = 2` on `CubicTwistZMod5`.

## Main declarations

* `NearSubspace.comap`, `NearVectorSpace.mem_span_iff_finsupp`,
  `NearVectorSpace.mem_span_singleton_iff`, `NearSubspace.comap_subtypeHom_span_singleton`
* `NearVectorSpace.ScalarLinearIndependent`, `NearVectorSpace.ScalarLinearIndepOn`,
  `NearVectorSpace.IsScalarBasis`, `NearVectorSpace.IsScalarBasis.repr`,
  `NearVectorSpace.IsScalarBasis.directSum_isInternal_span`,
  `NearVectorSpace.exists_scalarBasis`, `NearVectorSpace.IsScalarBasis.card_eq_of_isScalarBasis`
* `NearVectorSpace.nearDim`, `NearVectorSpace.nearDim_eq_of_equiv`,
  `NearVectorSpace.nearDim_finsupp`, `NearVectorSpace.nearDim_eq_rank_of_divisionRing`
* `NearVectorSpace.elemDim`, `NearVectorSpace.exists_finset_quasiKernel_sum_span_directSum`,
  `NearVectorSpace.elemDim_eq_nearDim_span`, `NearVectorSpace.elemDim_coe`,
  `NearVectorSpace.elemDim_directSum_of_isRegularDecompFamily`

## References

* Leandro Boonzaaier, Sophie Marques, Daniella Moore, *Distributive decomposition of near-vector
  spaces*, arXiv:2407.17134 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NearSubspace

section ComapAPI

variable {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] {η : F₁ ≃* F₂}
  {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]

/-- Pull back a near-subspace along a near-vector space homomorphism. -/
def comap (θ : NearVectorSpaceHom η V₁ V₂) (U : NearSubspace F₂ V₂) : NearSubspace F₁ V₁ where
  toAddSubgroup := U.toAddSubgroup.comap θ.toAddMonoidHom
  smul_mem' α v hv := by change θ (α • v) ∈ U; rw [θ.map_smul]; exact U.smul_mem (η α) hv

/-- Definitional carrier expansion of `NearSubspace.comap`. -/
theorem comap_def (θ : NearVectorSpaceHom η V₁ V₂) (U : NearSubspace F₂ V₂) :
    (U.comap θ : Set V₁) = {v : V₁ | θ v ∈ U} := by rfl

/-- Elementwise characterization of membership in `NearSubspace.comap`. -/
@[simp]
theorem mem_comap (θ : NearVectorSpaceHom η V₁ V₂) (U : NearSubspace F₂ V₂) {v : V₁} :
    v ∈ U.comap θ ↔ θ v ∈ U := Iff.rfl

end ComapAPI

end NearSubspace

namespace NearVectorSpace

private theorem coe_finset_sum {F V ι : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    (W : NearSubspace F V) (s : Finset ι) (f : ι → W) :
    ((∑ i ∈ s, f i : W) : V) = ∑ i ∈ s, (f i : V) := by
  rw [← W.subtypeHom_apply, _root_.map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ W.subtypeHom_apply _

/-! ### 1. Quasi-kernel spans and scalar linear independence -/

section SpanFinsupp

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

private theorem addAt_smul_eq_add {u : V} (hu : u ∈ quasiKernel F V) (α β : F) :
    addAt F u α β • u = α • u + β • u := by
  by_cases hu0 : u = 0 <;> [simp [hu0, smul_zero]; exact addAt_spec hu hu0 α β]

private theorem addAt_zero_zero_eq_zero {u : V} (hu : u ∈ quasiKernel F V) :
    addAt F u (0 : F) 0 = 0 := by
  by_cases hu0 : u = 0 <;> [simp [hu0]; exact zero_addAt hu hu0 0]

/-- **Quasi-kernel span characterization**: when `s ⊆ quasiKernel F V`, `x` belongs to
`NearSubspace.span F s` if and only if it is a finitely-supported `F`-combination of `s`. -/
theorem mem_span_iff_finsupp {s : Set V} (hs : s ⊆ quasiKernel F V) {x : V} :
    x ∈ NearSubspace.span F s ↔ ∃ c : s →₀ F, c.sum (fun b α ↦ α • (b : V)) = x := by
  classical
  constructor
  · intro hx
    let H : NearSubspace F V :=
      { carrier := {y : V | ∃ c : s →₀ F, c.sum (fun b α ↦ α • (b : V)) = y}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro y₁ y₂ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          let f : s → F := fun b ↦ addAt F (b : V) (c₁ b) (c₂ b)
          have hf : ∀ b : s, f b ≠ 0 → b ∈ c₁.support ∪ c₂.support := fun b hfb ↦ by
            by_contra hb
            simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hb
            exact hfb (by dsimp [f]; rw [hb.1, hb.2, addAt_zero_zero_eq_zero (hs b.property)])
          refine ⟨Finsupp.onFinset (c₁.support ∪ c₂.support) f hf, ?_⟩
          rw [Finsupp.onFinset_sum hf (fun _ ↦ zero_smul _),
            Finset.sum_congr rfl fun b _ ↦ addAt_smul_eq_add (hs b.property) (c₁ b) (c₂ b),
            Finset.sum_add_distrib,
            ← Finsupp.sum_of_support_subset c₁ Finset.subset_union_left
              (fun b α ↦ α • (b : V)) (fun _ _ ↦ zero_smul _),
            ← Finsupp.sum_of_support_subset c₂ Finset.subset_union_right
              (fun b α ↦ α • (b : V)) (fun _ _ ↦ zero_smul _)]
        neg_mem' := by
          rintro y ⟨c, rfl⟩; refine ⟨c.mapRange ScalarGroup.signConj ScalarGroup.signConj_zero, ?_⟩
          rw [Finsupp.sum_mapRange_index (fun _ ↦ zero_smul _)]
          simp only [signConj_smul, Finsupp.sum, Finset.sum_neg_distrib]
        smul_mem' := by
          rintro lam y ⟨c, rfl⟩; refine ⟨c.mapRange (lam * ·) (mul_zero lam), ?_⟩
          rw [Finsupp.sum_mapRange_index (fun _ ↦ zero_smul _), Finsupp.sum, Finsupp.sum,
            smul_finset_sum]
          exact Finset.sum_congr rfl fun b _ ↦ mul_smul lam (c b) (b : V) }
    have hle : NearSubspace.span F s ≤ H := NearSubspace.span_le.mpr fun v hv ↦
      ⟨Finsupp.single ⟨v, hv⟩ (1 : F), by rw [Finsupp.sum_single_index (zero_smul _), one_smul]⟩
    exact hle hx
  · rintro ⟨c, rfl⟩; rw [Finsupp.sum]
    exact sum_mem fun b _ ↦
      (NearSubspace.span F s).smul_mem (c b) (NearSubspace.subset_span b.property)

/-- Membership in `NearSubspace.span F {q}` for `q ∈ Q(V)` is being a scalar multiple of `q`. -/
@[simp]
theorem mem_span_singleton_iff {q : V} (hq : q ∈ quasiKernel F V) {x : V} :
    x ∈ NearSubspace.span F {q} ↔ ∃ α : F, α • q = x := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (mem_span_iff_finsupp (Set.singleton_subset_iff.mpr hq)).mp hx
    refine ⟨c ⟨q, rfl⟩, hc.symm ▸ ?_⟩; symm
    exact Finsupp.sum_eq_single (⟨q, rfl⟩ : ({q} : Set V))
      (fun b _ hne ↦ absurd (Subtype.ext (Set.mem_singleton_iff.mp b.property)) hne)
      (fun _ ↦ zero_smul _)
  · rintro ⟨α, rfl⟩; exact (NearSubspace.span F {q}).smul_mem α (NearSubspace.subset_span rfl)

end SpanFinsupp

end NearVectorSpace

namespace NearSubspace

/-- Pulling back `span F {q}` along `W.subtypeHom` when `q ∈ W` recovers `span F {⟨q, hqW⟩}`. -/
theorem comap_subtypeHom_span_singleton {F V : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] (W : NearSubspace F V) {q : V}
    (hqQ : q ∈ NearVectorSpace.quasiKernel F V) (hqW : q ∈ W) :
    (span F {q}).comap W.subtypeHom = span F {(⟨q, hqW⟩ : W)} := by
  ext w
  rw [mem_comap, subtypeHom_apply, NearVectorSpace.mem_span_singleton_iff hqQ,
    NearVectorSpace.mem_span_singleton_iff ((mem_quasiKernel_coe_iff W).mpr hqQ)]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, Subtype.ext hα⟩, fun ⟨α, hα⟩ ↦ ⟨α, congrArg Subtype.val hα⟩⟩

end NearSubspace

namespace NearVectorSpace

section IndependenceDefs

variable (F : Type*) {V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]

/-- A family `b : ι → V` is *scalarly linearly independent* over `F` if every `b i` lies in
`quasiKernel F V` and every vanishing finitely-supported `F`-combination of `b` has `c = 0`. -/
def ScalarLinearIndependent {ι : Type*} (b : ι → V) : Prop :=
  (∀ i : ι, b i ∈ quasiKernel F V) ∧ ∀ c : ι →₀ F, c.sum (fun i α ↦ α • b i) = 0 → c = 0

/-- Definitional expansion of `NearVectorSpace.ScalarLinearIndependent`. -/
theorem scalarLinearIndependent_def {ι : Type*} (b : ι → V) :
    ScalarLinearIndependent F b = ((∀ i : ι, b i ∈ quasiKernel F V) ∧
      ∀ c : ι →₀ F, c.sum (fun i α ↦ α • b i) = 0 → c = 0) := by rfl

/-- Elementwise characterization of `NearVectorSpace.ScalarLinearIndependent`. -/
theorem scalarLinearIndependent_iff {ι : Type*} {b : ι → V} :
    ScalarLinearIndependent F b ↔ (∀ i : ι, b i ∈ quasiKernel F V) ∧
      ∀ c : ι →₀ F, c.sum (fun i α ↦ α • b i) = 0 → c = 0 := Iff.rfl

/-- A subset `s : Set V` is *scalarly linearly independent* if `Subtype.val : s → V` is scalarly
linearly independent. -/
def ScalarLinearIndepOn (s : Set V) : Prop := ScalarLinearIndependent F (Subtype.val : s → V)

/-- Definitional expansion of `NearVectorSpace.ScalarLinearIndepOn`. -/
theorem scalarLinearIndepOn_def (s : Set V) :
    ScalarLinearIndepOn F s = ScalarLinearIndependent F (Subtype.val : s → V) := by rfl

/-- Characterization of `NearVectorSpace.ScalarLinearIndepOn`. -/
theorem scalarLinearIndepOn_iff {s : Set V} :
    ScalarLinearIndepOn F s ↔ ScalarLinearIndependent F (Subtype.val : s → V) := Iff.rfl

/-- A family `b : ι → V` is a *scalar basis* of `V` over `F` if it is scalarly linearly
independent and spans `⊤`. -/
def IsScalarBasis {ι : Type*} (b : ι → V) : Prop :=
  ScalarLinearIndependent F b ∧ NearSubspace.span F (Set.range b) = ⊤

/-- Definitional expansion of `NearVectorSpace.IsScalarBasis`. -/
theorem isScalarBasis_def {ι : Type*} (b : ι → V) :
    IsScalarBasis F b =
      (ScalarLinearIndependent F b ∧ NearSubspace.span F (Set.range b) = ⊤) := by rfl

/-- Characterization of `NearVectorSpace.IsScalarBasis`. -/
theorem isScalarBasis_iff {ι : Type*} {b : ι → V} :
    IsScalarBasis F b ↔ ScalarLinearIndependent F b ∧ NearSubspace.span F (Set.range b) = ⊤ :=
  Iff.rfl

end IndependenceDefs

section IndependenceAPI

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]

/-- Every member of a scalarly linearly independent family lies in the quasi-kernel. -/
theorem ScalarLinearIndependent.mem_quasiKernel {ι : Type*} {b : ι → V}
    (hb : ScalarLinearIndependent F b) (i : ι) : b i ∈ quasiKernel F V :=
  ((scalarLinearIndependent_iff F).mp hb).1 i

/-- A vanishing finitely-supported combination of an independent family has zero coefficients. -/
theorem ScalarLinearIndependent.eq_zero_of_sum_eq_zero {ι : Type*} {b : ι → V}
    (hb : ScalarLinearIndependent F b) {c : ι →₀ F} (hc : c.sum (fun i α ↦ α • b i) = 0) :
    c = 0 := ((scalarLinearIndependent_iff F).mp hb).2 c hc

/-- Every member of a scalarly linearly independent subset lies in the quasi-kernel. -/
theorem ScalarLinearIndepOn.subset_quasiKernel {s : Set V} (hs : ScalarLinearIndepOn F s) :
    s ⊆ quasiKernel F V :=
  fun x hx ↦ ((scalarLinearIndepOn_iff F).mp hs).mem_quasiKernel ⟨x, hx⟩

/-- A scalarly linearly independent family cannot contain `0`. -/
theorem ScalarLinearIndependent.ne_zero [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : ScalarLinearIndependent F b) (i : ι) : b i ≠ 0 := fun hi ↦
  one_ne_zero (Finsupp.single_eq_zero.mp (hb.eq_zero_of_sum_eq_zero
    (by rw [Finsupp.sum_single_index (zero_smul _), hi, smul_zero] :
      (Finsupp.single i (1 : F)).sum (fun j α ↦ α • b j) = 0)))

/-- Every scalarly linearly independent family is injective. -/
theorem ScalarLinearIndependent.injective [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : ScalarLinearIndependent F b) : Function.Injective b := by
  classical
  intro i j hij; by_contra hne
  let f : ι → F := fun k ↦ if k = i then 1 else if k = j then ScalarGroup.signElem else 0
  have hf : ∀ k, f k ≠ 0 → k ∈ ({i, j} : Finset ι) := fun k hfk ↦ by
    by_contra hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hfk (by simp [f, hk.1, hk.2])
  let c : ι →₀ F := Finsupp.onFinset {i, j} f hf
  have hsum : c.sum (fun k α ↦ α • b k) = 0 := by
    rw [Finsupp.onFinset_sum hf (fun _ ↦ zero_smul _), Finset.sum_pair hne]
    simp [f, Ne.symm hne, one_smul, signElem_smul, hij]
  have hci : c i = 0 := congrArg (fun g : ι →₀ F ↦ g i) (hb.eq_zero_of_sum_eq_zero hsum)
  simp [c, f] at hci

/-- Precomposing a scalarly linearly independent family with an injection preserves independence. -/
theorem ScalarLinearIndependent.comp_injective {ι ι' : Type*} {b : ι → V}
    (hb : ScalarLinearIndependent F b) {g : ι' → ι} (hg : Function.Injective g) :
    ScalarLinearIndependent F (b ∘ g) := by
  rw [scalarLinearIndependent_iff]
  refine ⟨fun i' ↦ hb.mem_quasiKernel (g i'), fun c hc ↦ ?_⟩
  have hsum : (c.embDomain ⟨g, hg⟩).sum (fun i α ↦ α • b i) = 0 := by
    simpa [Finsupp.sum_embDomain] using hc
  exact Finsupp.embDomain_eq_zero.mp (hb.eq_zero_of_sum_eq_zero hsum)

/-- Reindexing a scalarly linearly independent family along an equivalence preserves
independence. -/
theorem ScalarLinearIndependent.comp_equiv {ι ι' : Type*} {b : ι → V}
    (hb : ScalarLinearIndependent F b) (e : ι' ≃ ι) :
    ScalarLinearIndependent F (b ∘ e) := hb.comp_injective e.injective

/-- Scaling each vector in an independent family by a nonzero scalar preserves independence. -/
theorem ScalarLinearIndependent.smul_of_ne_zero [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : ScalarLinearIndependent F b) {lam : ι → F} (hlam : ∀ i, lam i ≠ 0) :
    ScalarLinearIndependent F (fun i ↦ lam i • b i) := by
  classical
  rw [scalarLinearIndependent_iff]
  refine ⟨fun i ↦ smul_mem_quasiKernel (hb.mem_quasiKernel i) (lam i), fun c hc ↦ ?_⟩
  let f : ι → F := fun i ↦ c i * lam i
  have hf : ∀ i, f i ≠ 0 → i ∈ c.support := fun i hfi ↦ by
    by_contra hi; exact hfi (by simp [f, Finsupp.notMem_support_iff.mp hi])
  let c' : ι →₀ F := Finsupp.onFinset c.support f hf
  have hsum : c'.sum (fun i α ↦ α • b i) = 0 := by
    rw [Finsupp.onFinset_sum hf (fun _ ↦ zero_smul _)]
    exact (Finset.sum_congr rfl fun i _ ↦ mul_smul (c i) (lam i) (b i)).trans hc
  ext i
  have hci : c i * lam i = 0 := by
    simpa [c', f] using congrArg (fun g : ι →₀ F ↦ g i) (hb.eq_zero_of_sum_eq_zero hsum)
  exact (mul_eq_zero.mp hci).resolve_right (hlam i)

/-- The empty set is scalarly linearly independent. -/
theorem scalarLinearIndepOn_empty : ScalarLinearIndepOn F (∅ : Set V) := by
  rw [scalarLinearIndepOn_iff, scalarLinearIndependent_iff]
  exact ⟨fun x ↦ False.elim x.property, fun _ _ ↦ by ext x; exact False.elim x.property⟩

/-- Monotonicity of `ScalarLinearIndepOn` under set inclusion. -/
theorem ScalarLinearIndepOn.mono {s t : Set V} (hst : s ⊆ t) (ht : ScalarLinearIndepOn F t) :
    ScalarLinearIndepOn F s :=
  ((scalarLinearIndepOn_iff F).mp ht).comp_injective (Set.inclusion_injective hst)

/-- The range of a scalarly linearly independent family is scalarly linearly independent. -/
theorem ScalarLinearIndependent.scalarLinearIndepOn_range [NearVectorSpace F V] {ι : Type*}
    {b : ι → V} (hb : ScalarLinearIndependent F b) : ScalarLinearIndepOn F (Set.range b) := by
  have h : (Subtype.val : Set.range b → V) = b ∘ (Equiv.ofInjective b hb.injective).symm := by
    funext y; exact (Equiv.apply_ofInjective_symm hb.injective y).symm
  rw [scalarLinearIndepOn_iff, h]; exact hb.comp_equiv (Equiv.ofInjective b hb.injective).symm

/-- A vector in an independent family does not lie in the span of the remaining vectors. -/
theorem ScalarLinearIndependent.notMem_span_image_ne [NearVectorSpace F V] {ι : Type*}
    {b : ι → V} (hb : ScalarLinearIndependent F b) (i₀ : ι) :
    b i₀ ∉ NearSubspace.span F (b '' {i : ι | i ≠ i₀}) := by
  classical
  intro hmem
  have hsubQ : b '' {i : ι | i ≠ i₀} ⊆ quasiKernel F V := by
    rintro y ⟨i, _, rfl⟩; exact hb.mem_quasiKernel i
  obtain ⟨c, hc⟩ := (mem_span_iff_finsupp hsubQ).mp hmem
  let g : ↥(b '' {i : ι | i ≠ i₀}) → ι := fun y ↦ y.property.choose
  have hg_spec : ∀ y, g y ≠ i₀ ∧ b (g y) = (y : V) := fun y ↦ y.property.choose_spec
  have hg_inj : Function.Injective g := fun y₁ y₂ h ↦
    Subtype.ext ((hg_spec y₁).2.symm.trans ((congrArg b h).trans (hg_spec y₂).2))
  let c₀ : ι →₀ F := c.embDomain ⟨g, hg_inj⟩
  have hc₀_i₀ : c₀ i₀ = 0 :=
    Finsupp.embDomain_of_notMem_range _ _ _ fun ⟨y, hy⟩ ↦ (hg_spec y).1 hy
  let c₁ : ι →₀ F := c₀.update i₀ ScalarGroup.signElem
  have hc₁_sum : c₁.sum (fun i α ↦ α • b i) = 0 := by
    rw [← Finsupp.add_sum_erase' c₁ i₀ _ (fun _ ↦ zero_smul _)]
    have her : c₁.erase i₀ = c₀ := by ext i; by_cases hi : i = i₀ <;> simp [c₁, hi, hc₀_i₀]
    have herase : (c₁.erase i₀).sum (fun i α ↦ α • b i) = c.sum (fun y α ↦ α • (y : V)) := by
      rw [her, Finsupp.sum_embDomain]
      exact Finsupp.sum_congr fun y _ ↦ congrArg (c y • ·) (hg_spec y).2
    rw [show c₁ i₀ = ScalarGroup.signElem by simp [c₁], signElem_smul, herase, hc, neg_add_cancel]
  have hval : c₁ i₀ = 0 := congrArg (fun f : ι →₀ F ↦ f i₀) (hb.eq_zero_of_sum_eq_zero hc₁_sum)
  simp [c₁] at hval

/-- Near-vector space isomorphisms preserve scalar linear independence. -/
theorem ScalarLinearIndependent.map_equiv {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂]
    {η : F₁ ≃* F₂} {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]
    [NearVectorSpace F₁ V₁] {ι : Type*} {b : ι → V₁}
    (hb : ScalarLinearIndependent F₁ b) (θ : NearVectorSpaceEquiv η V₁ V₂) :
    ScalarLinearIndependent F₂ (θ ∘ b) := by
  rw [scalarLinearIndependent_iff]
  refine ⟨fun i ↦ θ.mem_quasiKernel_iff.mp (hb.mem_quasiKernel i), fun c hc ↦ ?_⟩
  let c' : ι →₀ F₁ := c.mapRange η.symm (map_zero η.symm)
  have hsum : θ (c'.sum (fun i α ↦ α • b i)) = 0 := by
    rw [Finsupp.sum_mapRange_index (fun _ ↦ zero_smul _), Finsupp.sum, _root_.map_sum θ]
    calc
      ∑ x ∈ c.support, θ (c' x • b x) = ∑ x ∈ c.support, c x • (θ ∘ b) x :=
        Finset.sum_congr rfl fun i _ ↦ by
          change θ (η.symm (c i) • b i) = c i • θ (b i); rw [θ.map_smul, η.apply_symm_apply]
      _ = 0 := hc
  have hc' := hb.eq_zero_of_sum_eq_zero (θ.injective (hsum.trans (_root_.map_zero θ).symm))
  ext i; exact η.symm.injective (by simpa [c'] using congrArg (fun f : ι →₀ F₁ ↦ f i) hc')

/-- Every scalar basis is scalarly linearly independent. -/
theorem IsScalarBasis.scalarLinearIndependent {ι : Type*} {b : ι → V} (hb : IsScalarBasis F b) :
    ScalarLinearIndependent F b := ((isScalarBasis_iff F).mp hb).1

/-- The span of a scalar basis equals `⊤`. -/
theorem IsScalarBasis.span_eq_top {ι : Type*} {b : ι → V} (hb : IsScalarBasis F b) :
    NearSubspace.span F (Set.range b) = ⊤ := ((isScalarBasis_iff F).mp hb).2

/-- Every vector in a scalar basis lies in the quasi-kernel. -/
theorem IsScalarBasis.mem_quasiKernel {ι : Type*} {b : ι → V} (hb : IsScalarBasis F b) (i : ι) :
    b i ∈ quasiKernel F V := hb.scalarLinearIndependent.mem_quasiKernel i

/-- Scaling each vector of a scalar basis by a nonzero scalar yields a scalar basis. -/
theorem IsScalarBasis.smul_of_ne_zero [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : IsScalarBasis F b) {lam : ι → F} (hlam : ∀ i, lam i ≠ 0) :
    IsScalarBasis F (fun i ↦ lam i • b i) := by
  rw [isScalarBasis_iff]
  refine ⟨hb.scalarLinearIndependent.smul_of_ne_zero hlam, le_antisymm le_top ?_⟩
  rw [← hb.span_eq_top, NearSubspace.span_le]; rintro _ ⟨i, rfl⟩
  rw [← inv_smul_smul (hlam i) (b i)]
  exact (NearSubspace.span F _).smul_mem (lam i)⁻¹ (NearSubspace.subset_span ⟨i, rfl⟩)

/-- Reindexing a scalar basis along an equivalence yields a scalar basis. -/
theorem IsScalarBasis.comp_equiv {ι ι' : Type*} {b : ι → V} (hb : IsScalarBasis F b)
    (e : ι' ≃ ι) : IsScalarBasis F (b ∘ e) := by
  rw [isScalarBasis_iff, e.surjective.range_comp b]
  exact ⟨hb.scalarLinearIndependent.comp_equiv e, hb.span_eq_top⟩

/-- Near-vector space isomorphisms transport scalar bases to scalar bases. -/
theorem IsScalarBasis.map_equiv {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂]
    {η : F₁ ≃* F₂} {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]
    [NearVectorSpace F₁ V₁] [NearVectorSpace F₂ V₂] {ι : Type*} {b : ι → V₁}
    (hb : IsScalarBasis F₁ b) (θ : NearVectorSpaceEquiv η V₁ V₂) :
    IsScalarBasis F₂ (θ ∘ b) := by
  rw [isScalarBasis_iff]
  refine ⟨hb.scalarLinearIndependent.map_equiv θ, le_antisymm le_top fun w _ ↦ ?_⟩
  let W₁ : NearSubspace F₁ V₁ :=
    (NearSubspace.span F₂ (Set.range (θ ∘ b))).comap θ.toNearVectorSpaceHom
  have hle : NearSubspace.span F₁ (Set.range b) ≤ W₁ := NearSubspace.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, NearSubspace.mem_comap, θ.coe_toNearVectorSpaceHom]
    exact NearSubspace.subset_span ⟨i, rfl⟩)
  have hw := (NearSubspace.mem_comap _ _).mp
    (hle (hb.span_eq_top ▸ NearSubspace.mem_top (θ.symm w)))
  rwa [θ.coe_toNearVectorSpaceHom, θ.apply_symm_apply] at hw

/-- Every vector in `V` has a unique finitely-supported expansion in a scalar basis. -/
theorem IsScalarBasis.existsUnique_finsupp [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : IsScalarBasis F b) (x : V) :
    ∃! c : ι →₀ F, c.sum (fun i α ↦ α • b i) = x := by
  classical
  have hsubQ : Set.range b ⊆ quasiKernel F V := by rintro _ ⟨i, rfl⟩; exact hb.mem_quasiKernel i
  obtain ⟨c₀, hc₀⟩ :=
    (mem_span_iff_finsupp hsubQ).mp (hb.span_eq_top ▸ NearSubspace.mem_top x)
  let e : ι ≃ Set.range b := Equiv.ofInjective b hb.scalarLinearIndependent.injective
  let c : ι →₀ F := c₀.embDomain e.symm.toEmbedding
  have hcx : c.sum (fun i α ↦ α • b i) = x := by
    rw [Finsupp.sum_embDomain]
    refine (Finsupp.sum_congr fun y _ ↦ ?_).trans hc₀
    change c₀ y • b (e.symm y) = c₀ y • (y : V)
    rw [Equiv.apply_ofInjective_symm hb.scalarLinearIndependent.injective]
  refine ⟨c, hcx, fun c₁ hc₁ ↦ ?_⟩
  let f : ι → F := fun i ↦ addAt F (b i) (c₁ i) (ScalarGroup.signConj (c i))
  have hf : ∀ i, f i ≠ 0 → i ∈ c₁.support ∪ c.support := fun i hfi ↦ by
    by_contra hi; simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hi
    exact hfi (by
      dsimp [f]; rw [hi.1, hi.2, ScalarGroup.signConj_zero,
        addAt_zero_zero_eq_zero (hb.mem_quasiKernel i)])
  let d : ι →₀ F := Finsupp.onFinset (c₁.support ∪ c.support) f hf
  have hsum_d : d.sum (fun i α ↦ α • b i) = 0 := by
    rw [Finsupp.onFinset_sum hf (fun _ ↦ zero_smul _)]
    have hc₁' : ∑ i ∈ c₁.support ∪ c.support, c₁ i • b i = x := by
      rwa [← Finsupp.sum_of_support_subset c₁ Finset.subset_union_left
        (fun i α ↦ α • b i) (fun _ _ ↦ zero_smul _)]
    have hc' : ∑ i ∈ c₁.support ∪ c.support, c i • b i = x := by
      rwa [← Finsupp.sum_of_support_subset c Finset.subset_union_right
        (fun i α ↦ α • b i) (fun _ _ ↦ zero_smul _)]
    calc
      ∑ i ∈ c₁.support ∪ c.support, f i • b i
          = ∑ i ∈ c₁.support ∪ c.support, (c₁ i • b i - c i • b i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [addAt_spec (hb.mem_quasiKernel i) (hb.scalarLinearIndependent.ne_zero i),
            signConj_smul, ← sub_eq_add_neg]
      _ = (∑ i ∈ c₁.support ∪ c.support, c₁ i • b i) -
            (∑ i ∈ c₁.support ∪ c.support, c i • b i) := by rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hc₁', hc', sub_self]
  ext i
  have hdi : addAt F (b i) (c₁ i) (ScalarGroup.signConj (c i)) = 0 := by
    simpa [d, f] using congrArg (fun g : ι →₀ F ↦ g i)
      (hb.scalarLinearIndependent.eq_zero_of_sum_eq_zero hsum_d)
  have hsub : c₁ i • b i - c i • b i = 0 := by
    rw [sub_eq_add_neg, ← signConj_smul,
      ← addAt_spec (hb.mem_quasiKernel i) (hb.scalarLinearIndependent.ne_zero i), hdi, zero_smul]
  exact smul_left_cancel (hb.scalarLinearIndependent.ne_zero i) (sub_eq_zero.mp hsub)

/-- The unique finitely-supported coordinate representation of `x : V` in a scalar basis `b`. -/
noncomputable def IsScalarBasis.repr [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : IsScalarBasis F b) (x : V) : ι →₀ F := (hb.existsUnique_finsupp x).choose

/-- Expanding `hb.repr x` recovers `x`. -/
@[simp]
theorem IsScalarBasis.sum_repr [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : IsScalarBasis F b) (x : V) :
    (hb.repr x).sum (fun i α ↦ α • b i) = x := (hb.existsUnique_finsupp x).choose_spec.1

/-- Uniqueness of coordinates with respect to a scalar basis `b`. -/
theorem IsScalarBasis.eq_repr_of_sum_eq [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : IsScalarBasis F b) {c : ι →₀ F} {x : V} (hc : c.sum (fun i α ↦ α • b i) = x) :
    c = hb.repr x := (hb.existsUnique_finsupp x).choose_spec.2 c hc

/-- Coordinates of a basis vector `b i` with respect to `b`. -/
@[simp]
theorem IsScalarBasis.repr_self [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : IsScalarBasis F b) (i : ι) : hb.repr (b i) = Finsupp.single i (1 : F) :=
  (hb.eq_repr_of_sum_eq (by rw [Finsupp.sum_single_index (zero_smul _), one_smul])).symm

/-- Coordinates of `0` with respect to `b`. -/
@[simp]
theorem IsScalarBasis.repr_zero [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : IsScalarBasis F b) : hb.repr (0 : V) = 0 := (hb.eq_repr_of_sum_eq (by simp)).symm

/-- Scaling a vector scales its coordinates on the left. -/
@[simp]
theorem IsScalarBasis.repr_smul [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : IsScalarBasis F b) (lam : F) (x : V) :
    hb.repr (lam • x) = (hb.repr x).mapRange (lam * ·) (mul_zero lam) := by
  symm; refine hb.eq_repr_of_sum_eq ?_
  rw [Finsupp.sum_mapRange_index (fun _ ↦ zero_smul _), Finsupp.sum]
  calc
    ∑ i ∈ (hb.repr x).support, (lam * hb.repr x i) • b i
        = ∑ i ∈ (hb.repr x).support, lam • (hb.repr x i • b i) :=
      Finset.sum_congr rfl fun i _ ↦ mul_smul lam (hb.repr x i) (b i)
    _ = lam • (hb.repr x).sum (fun i α ↦ α • b i) := (smul_finset_sum _ _ _).symm
    _ = lam • x := by rw [hb.sum_repr]

/-- Every scalar basis decomposes `V` as the internal direct sum of `NearSubspace.span F {b i}`. -/
theorem IsScalarBasis.directSum_isInternal_span [NearVectorSpace F V] {ι : Type*} [DecidableEq ι]
    {b : ι → V} (hb : IsScalarBasis F b) :
    DirectSum.IsInternal (fun i ↦ NearSubspace.span F {b i}) := by
  classical
  refine ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩
  · rw [← sub_eq_zero]; let z := x - y
    have hz : DirectSum.coeAddMonoidHom (fun i ↦ NearSubspace.span F {b i}) z = 0 := by
      rw [map_sub, hxy, sub_self]
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum] at hz
    have hcoeff : ∀ i : ι, ∃ α : F, α • b i = (z i : V) := fun i ↦
      (mem_span_singleton_iff (hb.mem_quasiKernel i)).mp (z i).property
    let f : ι → F := fun i ↦ if i ∈ z.support then (hcoeff i).choose else 0
    have hf : ∀ i, f i ≠ 0 → i ∈ z.support := fun i hfi ↦ by
      by_contra hnot; simp only [f, hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hfi
    let c : ι →₀ F := Finsupp.onFinset z.support f hf
    have hsum : c.sum (fun i α ↦ α • b i) = 0 := by
      rw [Finsupp.onFinset_sum hf (fun _ ↦ zero_smul _)]
      exact (Finset.sum_congr rfl fun i hi ↦ by
        simp only [f, hi, ↓reduceIte]; exact (hcoeff i).choose_spec).trans hz
    have hc0 := hb.scalarLinearIndependent.eq_zero_of_sum_eq_zero hsum
    refine DFinsupp.ext fun i ↦ ?_
    by_cases hi : i ∈ z.support
    · have hci : f i = 0 := by simpa [c] using congrArg (fun g : ι →₀ F ↦ g i) hc0
      refine Subtype.ext ?_; change (z i : V) = 0
      rw [← (hcoeff i).choose_spec]; simp only [f, hi, ↓reduceIte] at hci; rw [hci, zero_smul]
    · exact DFinsupp.notMem_support_iff.mp hi
  · refine ⟨∑ i ∈ (hb.repr v).support, DirectSum.of (fun i ↦ ↥(NearSubspace.span F {b i})) i
      ⟨hb.repr v i • b i,
        (NearSubspace.span F {b i}).smul_mem (hb.repr v i) (NearSubspace.subset_span rfl)⟩, ?_⟩
    rw [_root_.map_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ DirectSum.coeAddMonoidHom_of _ _ _).trans (hb.sum_repr v)

/-- The family of one-dimensional spans of a scalarly linearly independent family is
`iSupIndep`. -/
theorem ScalarLinearIndependent.iSupIndep_span [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : ScalarLinearIndependent F b) : iSupIndep (fun i ↦ NearSubspace.span F {b i}) := by
  rw [iSupIndep_def]; intro i₀ x hx₁ hx₂; rw [le_bot_iff]; by_contra hxbot
  obtain ⟨v, hvx, hv0⟩ : ∃ v ∈ x, v ≠ 0 := by
    by_contra h0; push Not at h0; exact hxbot (le_bot_iff.mp fun v hv ↦ h0 v hv)
  obtain ⟨α, rfl⟩ := (mem_span_singleton_iff (hb.mem_quasiKernel i₀)).mp (hx₁ hvx)
  have hα : α ≠ 0 := fun h ↦ hv0 (by simp [h, zero_smul])
  have hle : (⨆ (j) (_ : j ≠ i₀), NearSubspace.span F {b j}) ≤
      NearSubspace.span F (b '' {j : ι | j ≠ i₀}) := iSup_le fun j ↦ iSup_le fun hj ↦
    NearSubspace.span_mono (Set.singleton_subset_iff.mpr ⟨j, hj, rfl⟩)
  exact hb.notMem_span_image_ne i₀ (by
    rw [← inv_smul_smul hα (b i₀)]
    exact (NearSubspace.span F _).smul_mem α⁻¹ (hle (hx₂ hvx)))

/-- The family of one-dimensional spans of a scalar basis is `iSupIndep`. -/
theorem IsScalarBasis.iSupIndep_span [NearVectorSpace F V] {ι : Type*} {b : ι → V}
    (hb : IsScalarBasis F b) : iSupIndep (fun i ↦ NearSubspace.span F {b i}) :=
  hb.scalarLinearIndependent.iSupIndep_span

/-- The standard coordinate vectors `fun i ↦ Finsupp.single i (1 : F)` form a scalar basis of
`ι →₀ F` over any left near-field `F`. -/
theorem isScalarBasis_finsupp_single (F ι : Type*) [LeftNearField F] :
    IsScalarBasis F (fun i : ι ↦ Finsupp.single i (1 : F)) := by
  classical
  let _ : NearVectorSpace F (ι →₀ F) := finsupp F ι
  rw [isScalarBasis_iff, scalarLinearIndependent_iff]
  refine ⟨⟨fun i ↦ single_mem_quasiKernel i 1, fun c hc ↦ ?_⟩, le_antisymm le_top ?_⟩
  · ext j; have hj := congrArg (fun f : ι →₀ F ↦ f j) hc
    rw [Finsupp.sum, sum_apply] at hj
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
      zero_apply] at hj
    by_cases hjc : j ∈ c.support
    · simp only [Finset.sum_ite_eq, hjc, ↓reduceIte] at hj; exact hj
    · exact Finsupp.notMem_support_iff.mp hjc
  · intro x _; rw [← Finsupp.sum_single x, Finsupp.sum]
    refine sum_mem fun i _ ↦ ?_
    rw [show Finsupp.single i (x i) = x i • Finsupp.single i (1 : F) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    exact (NearSubspace.span F _).smul_mem (x i) (NearSubspace.subset_span ⟨i, rfl⟩)

end IndependenceAPI

/-! ### 2. Artin lifting and Zorn existence of scalar bases -/

section ArtinAndZorn

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- **Artin lifting lemma**: adjoining a quasi-kernel vector outside the span of a scalarly
linearly independent set preserves scalar linear independence. -/
theorem ScalarLinearIndepOn.insert {s : Set V} (hs : ScalarLinearIndepOn F s) {u : V}
    (huQ : u ∈ quasiKernel F V) (hu : u ∉ NearSubspace.span F s) :
    ScalarLinearIndepOn F (Insert.insert u s) := by
  classical
  rw [scalarLinearIndepOn_iff, scalarLinearIndependent_iff]
  refine ⟨fun x ↦ ?_, fun c hc ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp x.property with hx | hxs
    · exact hx.symm ▸ huQ
    · exact hs.subset_quasiKernel hxs
  · let u₀ : ↥(Insert.insert u s) := ⟨u, Set.mem_insert u s⟩
    have hcu₀ : c u₀ = 0 := by
      by_contra hne; rw [Finsupp.sum] at hc
      have hsub : c u₀ • u = -∑ b ∈ c.support.erase u₀, c b • (b : V) := by
        refine eq_neg_of_add_eq_zero_left ?_
        change c u₀ • (u₀ : V) + ∑ b ∈ c.support.erase u₀, c b • (b : V) = 0
        rwa [Finset.add_sum_erase c.support (fun b ↦ c b • (b : V))
          (Finsupp.mem_support_iff.mpr hne)]
      have hmem_sum : ∑ b ∈ c.support.erase u₀, c b • (b : V) ∈ NearSubspace.span F s :=
        sum_mem fun b hb ↦ (NearSubspace.span F s).smul_mem (c b) (NearSubspace.subset_span
          ((Set.mem_insert_iff.mp b.property).resolve_left
            fun heq ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext heq)))
      apply hu; rw [← inv_smul_smul hne u, hsub]
      exact (NearSubspace.span F s).smul_mem (c u₀)⁻¹ ((NearSubspace.span F s).neg_mem hmem_sum)
    let inc := Set.inclusion (Set.subset_insert u s)
    let hinj := Set.inclusion_injective (Set.subset_insert u s)
    have hsub_range : (c.support : Set ↥(Insert.insert u s)) ⊆ Set.range inc := fun b hb ↦
      ⟨⟨(b : V), (Set.mem_insert_iff.mp b.property).resolve_left fun heq ↦
        (fun heq' : b = u₀ ↦ Finsupp.mem_support_iff.mp hb (by rw [heq', hcu₀]))
          (Subtype.ext heq)⟩, rfl⟩
    let c' : s →₀ F := c.comapDomain inc hinj.injOn
    have hemb : c'.embDomain ⟨inc, hinj⟩ = c := Finsupp.embDomain_comapDomain hsub_range
    have hsum' : c'.sum (fun b α ↦ α • (b : V)) = 0 := by
      rw [← hemb, Finsupp.sum_embDomain] at hc; exact hc
    rw [← hemb, ((scalarLinearIndepOn_iff F).mp hs).eq_zero_of_sum_eq_zero hsum',
      Finsupp.embDomain_zero]

/-- **Zorn extension theorem**: any scalarly linearly independent subset `s ⊆ t` with
`t ⊆ quasiKernel F V` extends to a scalarly linearly independent subset `B ⊆ t` spanning
`NearSubspace.span F t`. -/
theorem ScalarLinearIndepOn.exists_maximal_extension {s t : Set V} (hs : ScalarLinearIndepOn F s)
    (hst : s ⊆ t) (ht : t ⊆ quasiKernel F V) :
    ∃ B : Set V, s ⊆ B ∧ B ⊆ t ∧ ScalarLinearIndepOn F B ∧
      NearSubspace.span F B = NearSubspace.span F t := by
  classical
  let S : Set (Set V) := {u : Set V | u ⊆ t ∧ ScalarLinearIndepOn F u}
  have H : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ S, ∀ u ∈ C, u ⊆ ub := by
    intro C hCS hC hCne
    refine ⟨⋃₀ C, ⟨Set.sUnion_subset fun u hu ↦ (hCS hu).1, ?_⟩,
      fun u hu ↦ Set.subset_sUnion_of_mem hu⟩
    rw [scalarLinearIndepOn_iff, scalarLinearIndependent_iff]
    refine ⟨fun x ↦ ht (Set.sUnion_subset (fun u hu ↦ (hCS hu).1) x.property), fun c hc ↦ ?_⟩
    have hchain : ∀ (A : Finset (⋃₀ C)), ∃ u₀ ∈ C, ∀ x ∈ A, (x : V) ∈ u₀ := by
      intro A; induction A using Finset.induction_on with
      | empty =>
        obtain ⟨u₀, hu₀⟩ := hCne
        exact ⟨u₀, hu₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      | @insert x A _ ih =>
        obtain ⟨u₁, hu₁, hA⟩ := ih; obtain ⟨u₂, hu₂, hxu₂⟩ := x.property
        rcases hC.total hu₁ hu₂ with h12 | h21
        · exact ⟨u₂, hu₂, fun y hy ↦ (Finset.mem_insert.mp hy).elim
            (fun h ↦ h ▸ hxu₂) (fun hyA ↦ h12 (hA y hyA))⟩
        · exact ⟨u₁, hu₁, fun y hy ↦ (Finset.mem_insert.mp hy).elim
            (fun h ↦ h ▸ h21 hxu₂) (fun hyA ↦ hA y hyA)⟩
    obtain ⟨u₀, hu₀, hsup⟩ := hchain c.support
    let inc := Set.inclusion (Set.subset_sUnion_of_mem hu₀)
    let hinj := Set.inclusion_injective (Set.subset_sUnion_of_mem hu₀)
    let c₀ : u₀ →₀ F := c.comapDomain inc hinj.injOn
    have hemb : c₀.embDomain ⟨inc, hinj⟩ = c :=
      Finsupp.embDomain_comapDomain fun x hx ↦ ⟨⟨(x : V), hsup x hx⟩, rfl⟩
    have hsum₀ : c₀.sum (fun y α ↦ α • (y : V)) = 0 := by
      rw [← hemb, Finsupp.sum_embDomain] at hc; exact hc
    rw [← hemb, ((scalarLinearIndepOn_iff F).mp (hCS hu₀).2).eq_zero_of_sum_eq_zero hsum₀,
      Finsupp.embDomain_zero]
  obtain ⟨B, hsB, hBmax⟩ := zorn_subset_nonempty S H s ⟨hst, hs⟩
  refine ⟨B, hsB, hBmax.prop.1, hBmax.prop.2, le_antisymm (NearSubspace.span_mono hBmax.prop.1) ?_⟩
  rw [NearSubspace.span_le]; intro v hv; by_contra hvspan
  have hSins : Insert.insert v B ∈ S :=
    ⟨Set.insert_subset_iff.mpr ⟨hv, hBmax.prop.1⟩, hBmax.prop.2.insert (ht hv) hvspan⟩
  exact hvspan (NearSubspace.subset_span
    (hBmax.le_of_ge hSins (Set.subset_insert v B) (Set.mem_insert v B)))

end ArtinAndZorn

/-- **Existence of scalar bases**: every left near-vector space admits a scalar basis. -/
theorem exists_scalarBasis (F V : Type*) [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] : ∃ B : Set V, IsScalarBasis F (Subtype.val : B → V) := by
  obtain ⟨B, _, _, hBind, hBspan⟩ :=
    (scalarLinearIndepOn_empty (F := F) (V := V)).exists_maximal_extension
      (Set.empty_subset _) Set.Subset.rfl
  refine ⟨B, hBind, ?_⟩; rw [Subtype.range_coe, hBspan]; refine le_antisymm le_top ?_
  change (⊤ : AddSubgroup V) ≤ (NearSubspace.span F (quasiKernel F V)).toAddSubgroup
  rw [← closure_quasiKernel (F := F) (V := V), AddSubgroup.closure_le]
  exact NearSubspace.subset_span

/-! ### 3. Steinitz exchange and cardinal dimension invariance -/

section SteinitzAndCardinal

open scoped Cardinal

section SteinitzFinite

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- **Finite Steinitz exchange**: if `b₁ : Fin m → V` is scalarly linearly independent and
`b₂ : Fin n → V` is a quasi-kernel family spanning `⊤`, then `m ≤ n`. -/
theorem ScalarLinearIndependent.fin_le_of_span_eq_top {m n : ℕ} {b₁ : Fin m → V}
    {b₂ : Fin n → V} (hb₁ : ScalarLinearIndependent F b₁)
    (hb₂Q : ∀ j : Fin n, b₂ j ∈ quasiKernel F V)
    (hb₂sp : NearSubspace.span F (Set.range b₂) = ⊤) : m ≤ n := by
  classical
  have hstep : ∀ k ≤ m, ∃ s : Finset (Fin n), s.card + k = n ∧
      NearSubspace.span F ((b₁ '' {i : Fin m | (i : ℕ) < k}) ∪ (b₂ '' (s : Set (Fin n)))) =
        ⊤ := by
    intro k hk; induction k with
    | zero => refine ⟨Finset.univ, by simp, by simpa using hb₂sp⟩
    | succ k ih =>
      obtain ⟨s, hcard, hsp⟩ := ih (Nat.le_of_succ_le hk)
      let S₁ : Set V := b₁ '' {i : Fin m | (i : ℕ) < k}
      let S₂ : Set V := b₂ '' (s : Set (Fin n))
      have hsubQ : S₁ ∪ S₂ ⊆ quasiKernel F V := by
        rintro x (⟨i, _, rfl⟩ | ⟨j, _, rfl⟩); exacts [hb₁.mem_quasiKernel i, hb₂Q j]
      let i₀ : Fin m := ⟨k, hk⟩
      obtain ⟨c, hc⟩ :=
        (mem_span_iff_finsupp hsubQ).mp (hsp ▸ NearSubspace.mem_top (b₁ i₀))
      have hnot_all_S₁ : ∃ x ∈ c.support, (x : V) ∉ S₁ := by
        by_contra hall; push Not at hall
        have hcS₁ : b₁ i₀ ∈ NearSubspace.span F S₁ := by
          rw [← hc, Finsupp.sum]
          exact sum_mem fun x hx ↦
            (NearSubspace.span F S₁).smul_mem (c x) (NearSubspace.subset_span (hall x hx))
        have hS₁_sub : S₁ ⊆ b₁ '' {i : Fin m | i ≠ i₀} := fun y ⟨i, hi, heq⟩ ↦
          ⟨i, fun h ↦ Nat.ne_of_lt hi (congrArg Fin.val h), heq⟩
        exact hb₁.notMem_span_image_ne i₀ (NearSubspace.span_mono hS₁_sub hcS₁)
      obtain ⟨x₀, hx₀supp, hx₀S₁⟩ := hnot_all_S₁
      obtain ⟨j₀, hj₀s, hj₀eq⟩ := (Set.mem_union _ _ _).mp x₀.property |>.resolve_left hx₀S₁
      have hspos : 0 < s.card := Finset.card_pos.mpr ⟨j₀, hj₀s⟩
      refine ⟨s.erase j₀, by rw [Finset.card_erase_of_mem hj₀s]; omega, ?_⟩
      let S₁' : Set V := b₁ '' {i : Fin m | (i : ℕ) < k + 1}
      let S₂' : Set V := b₂ '' ((s.erase j₀ : Finset (Fin n)) : Set (Fin n))
      refine le_antisymm le_top ?_; rw [← hsp, NearSubspace.span_le]
      have hS₁_sub : S₁ ⊆ S₁' := fun y ⟨i, hi, he⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, he⟩
      have hj₀_mem : b₂ j₀ ∈ NearSubspace.span F (S₁' ∪ S₂') := by
        have hcx₀ : c x₀ ≠ 0 := Finsupp.mem_support_iff.mp hx₀supp
        have herase_mem :
            ∑ x ∈ c.support.erase x₀, c x • (x : V) ∈ NearSubspace.span F (S₁' ∪ S₂') := by
          refine sum_mem fun x hx ↦ (NearSubspace.span F _).smul_mem (c x)
            (NearSubspace.subset_span ?_)
          rcases x.property with hx1 | ⟨j, hj, hjeq⟩
          · exact Or.inl (hS₁_sub hx1)
          · exact Or.inr ⟨j, Finset.mem_erase.mpr ⟨fun hjj₀ ↦
              (Finset.mem_erase.mp hx).1 (Subtype.ext (by rw [← hjeq, hjj₀, hj₀eq])), hj⟩, hjeq⟩
        have hsub : c x₀ • b₂ j₀ = b₁ i₀ - ∑ x ∈ c.support.erase x₀, c x • (x : V) :=
          eq_sub_of_add_eq (by rw [← hc, Finsupp.sum, ← Finset.add_sum_erase _ _ hx₀supp, hj₀eq])
        rw [← inv_smul_smul hcx₀ (b₂ j₀), hsub]
        exact (NearSubspace.span F (S₁' ∪ S₂')).smul_mem (c x₀)⁻¹
          ((NearSubspace.span F _).sub_mem
            (NearSubspace.subset_span (Or.inl ⟨i₀, Nat.lt_succ_self k, rfl⟩)) herase_mem)
      rintro y (hy₁ | ⟨j, hj, rfl⟩)
      · exact NearSubspace.subset_span (Or.inl (hS₁_sub hy₁))
      · by_cases hjj₀ : j = j₀
        · rw [hjj₀]; exact hj₀_mem
        · exact NearSubspace.subset_span (Or.inr ⟨j, Finset.mem_erase.mpr ⟨hjj₀, hj⟩, rfl⟩)
  obtain ⟨s, hcard, _⟩ := hstep m le_rfl; omega

/-- Finite Steinitz exchange for arbitrary `Fintype` index types. -/
theorem ScalarLinearIndependent.card_le_of_span_eq_top {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] {b₁ : ι₁ → V} {b₂ : ι₂ → V} (hb₁ : ScalarLinearIndependent F b₁)
    (hb₂Q : ∀ j : ι₂, b₂ j ∈ quasiKernel F V)
    (hb₂sp : NearSubspace.span F (Set.range b₂) = ⊤) : Fintype.card ι₁ ≤ Fintype.card ι₂ :=
  (hb₁.comp_equiv (Fintype.equivFin ι₁).symm).fin_le_of_span_eq_top (fun _ ↦ hb₂Q _)
    (show NearSubspace.span F (Set.range (b₂ ∘ ⇑(Fintype.equivFin ι₂).symm)) = ⊤ by
      rw [(Fintype.equivFin ι₂).symm.surjective.range_comp b₂]; exact hb₂sp)

/-- If a finite quasi-kernel family spans `⊤`, any scalarly linearly independent family is
finite of cardinality at most `Nat.card ι₂`. -/
theorem ScalarLinearIndependent.finite_and_card_le_of_finite_span {ι₁ ι₂ : Type*} [Finite ι₂]
    {b₁ : ι₁ → V} {b₂ : ι₂ → V} (hb₁ : ScalarLinearIndependent F b₁)
    (hb₂Q : ∀ j : ι₂, b₂ j ∈ quasiKernel F V)
    (hb₂sp : NearSubspace.span F (Set.range b₂) = ⊤) :
    Finite ι₁ ∧ Nat.card ι₁ ≤ Nat.card ι₂ := by
  let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  have hfin : Finite ι₁ := by
    by_contra hinf; rw [not_finite_iff_infinite] at hinf
    have hle := (hb₁.comp_injective
      ((Infinite.natEmbedding ι₁).injective.comp
        (Fin.val_injective (n := Fintype.card ι₂ + 1)))).fin_le_of_span_eq_top
      (b₂ := b₂ ∘ (Fintype.equivFin ι₂).symm) (fun _ ↦ hb₂Q _)
      (by rw [(Fintype.equivFin ι₂).symm.surjective.range_comp b₂]; exact hb₂sp)
    omega
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact ⟨hfin, hb₁.card_le_of_span_eq_top hb₂Q hb₂sp⟩

universe u v in
private theorem isScalarBasis_card_le_of_infinite {ι₁ : Type u} {ι₂ : Type v}
    {b₁ : ι₁ → V} {b₂ : ι₂ → V} (hb₁ : IsScalarBasis F b₁) (hb₂ : IsScalarBasis F b₂)
    [Infinite ι₁] : Cardinal.lift.{u} #ι₂ ≤ Cardinal.lift.{v} #ι₁ := by
  let f : ι₁ → Set ι₂ := fun i ↦ ((hb₂.repr (b₁ i)).support : Set ι₂)
  have hunion : (⋃ i : ι₁, f i) = Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro j; by_contra hj
    simp only [f, Set.mem_iUnion, Finset.mem_coe, Finsupp.mem_support_iff, not_exists,
      not_not] at hj
    have hsub : Set.range b₁ ⊆ NearSubspace.span F (b₂ '' {k : ι₂ | k ≠ j}) := by
      rintro _ ⟨i, rfl⟩; rw [← hb₂.sum_repr (b₁ i), Finsupp.sum]
      exact sum_mem fun k hk ↦ (NearSubspace.span F _).smul_mem (hb₂.repr (b₁ i) k)
        (NearSubspace.subset_span ⟨k, fun h ↦ Finsupp.mem_support_iff.mp hk (h ▸ hj i), rfl⟩)
    have htop := le_antisymm le_top (hb₁.span_eq_top ▸ NearSubspace.span_le.mpr hsub)
    exact hb₂.scalarLinearIndependent.notMem_span_image_ne j (htop ▸ NearSubspace.mem_top _)
  have hle_union := Cardinal.mk_iUnion_le_lift f
  rw [hunion, Cardinal.mk_univ] at hle_union
  have hsup : (⨆ i : ι₁, Cardinal.lift.{u} #(f i)) ≤ Cardinal.aleph0 := ciSup_le' fun i ↦
    (Cardinal.lift_lt_aleph0.mpr
      (Cardinal.mk_lt_aleph0_iff.mpr (hb₂.repr (b₁ i)).support.finite_toSet.to_subtype)).le
  have hmul := mul_le_mul' (le_refl (Cardinal.lift.{v} #ι₁)) hsup
  rw [Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_lift.mpr (Cardinal.aleph0_le_mk ι₁))] at hmul
  exact hle_union.trans hmul

universe u v in
/-- **Basis cardinal invariance**: any two scalar bases of `V` over `F` have the same cardinality
up to universe lifting. -/
theorem IsScalarBasis.card_eq_of_isScalarBasis {ι₁ : Type u} {ι₂ : Type v} {b₁ : ι₁ → V}
    {b₂ : ι₂ → V} (hb₁ : IsScalarBasis F b₁) (hb₂ : IsScalarBasis F b₂) :
    Cardinal.lift.{v} #ι₁ = Cardinal.lift.{u} #ι₂ := by
  by_cases hfin₁ : Finite ι₁
  · obtain ⟨_, h21⟩ := hb₂.scalarLinearIndependent.finite_and_card_le_of_finite_span
      hb₁.mem_quasiKernel hb₁.span_eq_top
    obtain ⟨_, h12⟩ := hb₁.scalarLinearIndependent.finite_and_card_le_of_finite_span
      hb₂.mem_quasiKernel hb₂.span_eq_top
    let _ : Fintype ι₁ := Fintype.ofFinite ι₁; let _ : Fintype ι₂ := Fintype.ofFinite ι₂
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, Cardinal.lift_natCast, Cardinal.lift_natCast, le_antisymm h12 h21]
  · rw [not_finite_iff_infinite] at hfin₁
    have hinf₂ : Infinite ι₂ := by
      by_contra hnot; rw [not_infinite_iff_finite] at hnot
      have _ := (hb₁.scalarLinearIndependent.finite_and_card_le_of_finite_span
        hb₂.mem_quasiKernel hb₂.span_eq_top).1
      exact not_finite ι₁
    exact le_antisymm
      (isScalarBasis_card_le_of_infinite hb₂ hb₁) (isScalarBasis_card_le_of_infinite hb₁ hb₂)

end SteinitzFinite

universe u in
/-- The canonical dimension `nearDim F V` of a left near-vector space `V` over `F`, defined as the
cardinality of any scalar basis. -/
noncomputable def nearDim (F : Type*) (V : Type u) [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] : Cardinal.{u} := #(↥(Classical.choose (exists_scalarBasis F V)))

universe u in
/-- Definitional expansion of `NearVectorSpace.nearDim`. -/
theorem nearDim_def (F : Type*) (V : Type u) [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] :
    nearDim F V = #(↥(Classical.choose (exists_scalarBasis F V))) := by rfl

universe u w in
/-- Every scalar basis of `V` has cardinality equal to `nearDim F V` up to universe lifting. -/
theorem IsScalarBasis.cardinal_mk_eq_nearDim {F : Type*} {V : Type u} {ι : Type w}
    [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]
    {b : ι → V} (hb : IsScalarBasis F b) :
    Cardinal.lift.{u} #ι = Cardinal.lift.{w} (nearDim F V) := by
  rw [nearDim_def]
  exact hb.card_eq_of_isScalarBasis (Classical.choose_spec (exists_scalarBasis F V))

universe u in
/-- Same-universe specialization of `IsScalarBasis.cardinal_mk_eq_nearDim`. -/
theorem IsScalarBasis.mk_eq_nearDim {F : Type*} {V ι : Type u} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] {b : ι → V} (hb : IsScalarBasis F b) : #ι = nearDim F V := by
  simpa using hb.cardinal_mk_eq_nearDim

universe u w in
/-- Any scalarly linearly independent family has cardinality at most `nearDim F V`. -/
theorem ScalarLinearIndependent.cardinal_lift_le_nearDim {F : Type*} {V : Type u} {ι : Type w}
    [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]
    {b : ι → V} (hb : ScalarLinearIndependent F b) :
    Cardinal.lift.{u} #ι ≤ Cardinal.lift.{w} (nearDim F V) := by
  obtain ⟨B, hsub, _, hBind, hBspan⟩ :=
    hb.scalarLinearIndepOn_range.exists_maximal_extension
      hb.scalarLinearIndepOn_range.subset_quasiKernel Set.Subset.rfl
  have hBbasis : IsScalarBasis F (Subtype.val : B → V) := by
    refine ⟨hBind, ?_⟩; rw [Subtype.range_coe, hBspan]; refine le_antisymm le_top ?_
    change (⊤ : AddSubgroup V) ≤ (NearSubspace.span F (quasiKernel F V)).toAddSubgroup
    rw [← closure_quasiKernel (F := F) (V := V), AddSubgroup.closure_le]
    exact NearSubspace.subset_span
  have hle : Cardinal.lift.{u} #ι ≤ Cardinal.lift.{w} #B := Cardinal.lift_mk_le'.mpr
    ⟨⟨fun i ↦ ⟨b i, hsub ⟨i, rfl⟩⟩, fun _ _ heq ↦ hb.injective (congrArg Subtype.val heq)⟩⟩
  rwa [hBbasis.mk_eq_nearDim] at hle

universe u₁ u₂ in
/-- Dimension is invariant under near-vector space isomorphisms (general universe form). -/
theorem nearDim_congr_equiv {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] {η : F₁ ≃* F₂}
    {V₁ : Type u₁} {V₂ : Type u₂} [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]
    [NearVectorSpace F₁ V₁] [NearVectorSpace F₂ V₂] (θ : NearVectorSpaceEquiv η V₁ V₂) :
    Cardinal.lift.{u₂} (nearDim F₁ V₁) = Cardinal.lift.{u₁} (nearDim F₂ V₂) := by
  have h := ((Classical.choose_spec (exists_scalarBasis F₁ V₁)).map_equiv θ).cardinal_mk_eq_nearDim
  rwa [← nearDim_def F₁ V₁] at h

universe u in
/-- Dimension is invariant under near-vector space isomorphisms (same-universe form). -/
theorem nearDim_eq_of_equiv {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] {η : F₁ ≃* F₂}
    {V₁ V₂ : Type u} [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]
    [NearVectorSpace F₁ V₁] [NearVectorSpace F₂ V₂] (θ : NearVectorSpaceEquiv η V₁ V₂) :
    nearDim F₁ V₁ = nearDim F₂ V₂ := by simpa using nearDim_congr_equiv θ

section NearDimProps

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- Dimension is monotone under near-subspace inclusion. -/
theorem nearDim_le_of_le {W₁ W₂ : NearSubspace F V} (h : W₁ ≤ W₂) :
    nearDim F W₁ ≤ nearDim F W₂ := by
  let B₁ := Classical.choose (exists_scalarBasis F W₁)
  have hB₁ : IsScalarBasis F (Subtype.val : B₁ → W₁) :=
    Classical.choose_spec (exists_scalarBasis F W₁)
  let f : B₁ → W₂ := fun x ↦ ⟨(x : W₁).val, h (x : W₁).property⟩
  have hf : ScalarLinearIndependent F f := by
    rw [scalarLinearIndependent_iff]
    refine ⟨fun x ↦ (NearSubspace.mem_quasiKernel_coe_iff W₂).mpr
      ((NearSubspace.mem_quasiKernel_coe_iff W₁).mp (hB₁.mem_quasiKernel x)), fun c hc ↦ ?_⟩
    exact hB₁.scalarLinearIndependent.eq_zero_of_sum_eq_zero
      (Subtype.ext (by simpa [Finsupp.sum, f] using congrArg Subtype.val hc))
  simpa [nearDim_def, B₁] using hf.cardinal_lift_le_nearDim

/-- Every near-subspace has dimension at most the ambient space dimension. -/
theorem nearDim_subspace_le (W : NearSubspace F V) : nearDim F W ≤ nearDim F V :=
  (nearDim_le_of_le (le_top : W ≤ ⊤)).trans
    (le_of_eq (nearDim_eq_of_equiv (NearSubspace.topEquiv F V)))

/-- A left near-vector space has dimension `0` if and only if it is `Subsingleton`. -/
theorem nearDim_eq_zero_iff_subsingleton : nearDim F V = 0 ↔ Subsingleton V := by
  let B := Classical.choose (exists_scalarBasis F V)
  have hB : IsScalarBasis F (Subtype.val : B → V) :=
    Classical.choose_spec (exists_scalarBasis F V)
  constructor
  · intro h0; rw [nearDim_def] at h0
    have hB0 : IsEmpty B := Cardinal.mk_eq_zero_iff.mp h0
    have htop : (⊤ : NearSubspace F V) = ⊥ := by
      rw [← hB.span_eq_top, Set.range_eq_empty_iff.mpr hB0, NearSubspace.span_empty]
    exact ⟨fun x y ↦ (NearSubspace.mem_bot.mp (htop ▸ NearSubspace.mem_top x)).trans
      (NearSubspace.mem_bot.mp (htop ▸ NearSubspace.mem_top y)).symm⟩
  · intro _
    have _ : IsEmpty B := ⟨fun x ↦ hB.scalarLinearIndependent.ne_zero x (Subsingleton.elim _ _)⟩
    rw [nearDim_def, Cardinal.mk_eq_zero_iff]; infer_instance

end NearDimProps

/-- Every left near-field `F` viewed as a left near-vector space over itself has dimension `1`. -/
theorem nearDim_self (F : Type*) [LeftNearField F] [NearVectorSpace F F] : nearDim F F = 1 := by
  have hb : IsScalarBasis F (fun _ : Unit ↦ (1 : F)) := by
    rw [isScalarBasis_iff, scalarLinearIndependent_iff]
    refine ⟨⟨fun _ ↦ ?_, fun c hc ↦ ?_⟩, le_antisymm le_top ?_⟩
    · rw [mem_quasiKernel_iff]; exact fun α β ↦ ⟨α + β, by simp [smul_eq_mul]⟩
    · ext; simpa [Finsupp.sum_unique, smul_eq_mul] using hc
    · intro x _; rw [← mul_one x]
      exact (NearSubspace.span F _).smul_mem x (NearSubspace.subset_span ⟨(), rfl⟩)
  simpa using hb.cardinal_mk_eq_nearDim.symm

universe u v in
/-- The finitely-supported coordinate space `ι →₀ F` over a left near-field `F` has dimension
`Cardinal.lift.{v} #ι`. -/
theorem nearDim_finsupp (F : Type v) (ι : Type u) [LeftNearField F] [NearVectorSpace F (ι →₀ F)] :
    nearDim F (ι →₀ F) = Cardinal.lift.{v} #ι := by
  have h := (isScalarBasis_finsupp_single F ι).cardinal_mk_eq_nearDim.symm
  rwa [Cardinal.lift_id', Cardinal.lift_umax] at h

/-- Over a division ring `D`, `nearDim D V` coincides with `Module.rank D V`. -/
theorem nearDim_eq_rank_of_divisionRing (D V : Type*) [DivisionRing D] [AddCommGroup V]
    [Module D V] [NearVectorSpace D V] : nearDim D V = Module.rank D V := by
  let b := Module.Basis.ofVectorSpace D V
  have hb : IsScalarBasis D b := by
    rw [isScalarBasis_iff, scalarLinearIndependent_iff]
    refine ⟨⟨fun _ ↦ by rw [quasiKernel_eq_univ_of_module]; trivial, fun c hc ↦ ?_⟩,
      le_antisymm le_top ?_⟩
    · exact (linearIndependent_iff.mp b.linearIndependent) c
        (by simpa [Finsupp.linearCombination_apply] using hc)
    · intro v _
      have hv : (b.repr v).sum (fun i α ↦ α • b i) = v := by
        simpa [Finsupp.linearCombination_apply] using b.linearCombination_repr v
      rw [← hv, Finsupp.sum]
      exact sum_mem fun i _ ↦
        (NearSubspace.span D _).smul_mem (b.repr v i) (NearSubspace.subset_span ⟨i, rfl⟩)
  rw [← hb.mk_eq_nearDim, b.mk_eq_rank'']

end SteinitzAndCardinal

/-! ### 4. Element dimension, single-element decomposition, and regular-decomposition additivity -/

section ElementDimension

open scoped Cardinal

/-- The element dimension `elemDim F v` of `v : V`, defined as the minimum length of a finite
list of quasi-kernel vectors summing to `v`. -/
noncomputable def elemDim (F : Type*) {V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] (v : V) : ℕ := by
  classical
  exact Nat.find (show ∃ n : ℕ, ∃ l : List V,
    l.length = n ∧ (∀ u ∈ l, u ∈ quasiKernel F V) ∧ l.sum = v from
    let ⟨l, hlQ, hsum⟩ := exists_list_sum_quasiKernel (F := F) v
    ⟨l.length, l, rfl, hlQ, hsum⟩)

/-- Every vector `v` admits a list of quasi-kernel summands of length `elemDim F v`. -/
theorem elemDim_spec (F : Type*) {V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] (v : V) :
    ∃ l : List V, l.length = elemDim F v ∧ (∀ u ∈ l, u ∈ quasiKernel F V) ∧ l.sum = v := by
  classical
  exact Nat.find_spec (show ∃ n : ℕ, ∃ l : List V,
    l.length = n ∧ (∀ u ∈ l, u ∈ quasiKernel F V) ∧ l.sum = v from
    let ⟨l, hlQ, hsum⟩ := exists_list_sum_quasiKernel (F := F) v
    ⟨l.length, l, rfl, hlQ, hsum⟩)

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- Any representation of `v` as a list sum of quasi-kernel vectors has length at least
`elemDim F v`. -/
theorem elemDim_le_of_sum_quasiKernel {v : V} {l : List V}
    (hlQ : ∀ u ∈ l, u ∈ quasiKernel F V) (hsum : l.sum = v) :
    elemDim F v ≤ l.length := by classical exact Nat.find_min' _ ⟨l, rfl, hlQ, hsum⟩

/-- The zero vector has element dimension `0`. -/
@[simp]
theorem elemDim_zero : elemDim F (0 : V) = 0 :=
  Nat.eq_zero_of_le_zero <|
    elemDim_le_of_sum_quasiKernel (l := []) (fun _ h ↦ False.elim (List.not_mem_nil h)) rfl

/-- A vector has element dimension `0` if and only if it is `0`. -/
@[simp]
theorem elemDim_eq_zero_iff {v : V} : elemDim F v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ elemDim_zero⟩
  obtain ⟨l, hlen, _, hsum⟩ := elemDim_spec F v
  rw [← hsum, List.eq_nil_of_length_eq_zero (hlen.trans h), List.sum_nil]

/-- A vector has element dimension `1` if and only if it is a nonzero quasi-kernel vector. -/
theorem elemDim_eq_one_iff {v : V} : elemDim F v = 1 ↔ v ∈ quasiKernel F V ∧ v ≠ 0 := by
  constructor
  · intro h1; obtain ⟨l, hlen, hlQ, hsum⟩ := elemDim_spec F v
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans h1)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum
    refine ⟨hlQ u List.mem_cons_self, fun hu0 ↦ ?_⟩; rw [hu0, elemDim_zero] at h1; omega
  · rintro ⟨hvQ, hv0⟩
    have hle := elemDim_le_of_sum_quasiKernel (v := v) (l := [v])
      (fun u hu ↦ (List.mem_singleton.mp hu) ▸ hvQ) (by simp)
    rw [List.length_singleton] at hle
    have hne : elemDim F v ≠ 0 := fun h0 ↦ hv0 (elemDim_eq_zero_iff.mp h0)
    omega

private theorem list_map_smul_sum (lam : F) (l : List V) : (l.map (lam • ·)).sum = lam • l.sum := by
  induction l with
  | nil => simp [smul_zero]
  | cons u t ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, smul_add]

/-- Nonzero scalar multiplication preserves element dimension. -/
@[simp]
theorem elemDim_smul {lam : F} (hlam : lam ≠ 0) (v : V) :
    elemDim F (lam • v) = elemDim F v := by
  have hle : ∀ (μ : F) (w : V), elemDim F (μ • w) ≤ elemDim F w := fun μ w ↦ by
    obtain ⟨l, hlen, hlQ, hsum⟩ := elemDim_spec F w; rw [← hlen, ← List.length_map (μ • ·)]
    refine elemDim_le_of_sum_quasiKernel (fun x hx ↦ ?_) (by rw [list_map_smul_sum, hsum])
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact smul_mem_quasiKernel (hlQ u hu) μ
  exact le_antisymm (hle lam v)
    ((by rw [inv_smul_smul hlam] : elemDim F v = elemDim F (lam⁻¹ • (lam • v))) ▸
      hle lam⁻¹ (lam • v))

/-- Near-vector space isomorphisms preserve element dimension. -/
theorem elemDim_map_equiv {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] {η : F₁ ≃* F₂}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]
    [NearVectorSpace F₁ V₁] [NearVectorSpace F₂ V₂] (θ : NearVectorSpaceEquiv η V₁ V₂) (v : V₁) :
    elemDim F₂ (θ v) = elemDim F₁ v := by
  have hle1 : elemDim F₂ (θ v) ≤ elemDim F₁ v := by
    obtain ⟨l, hlen, hlQ, hsum⟩ := elemDim_spec F₁ v; rw [← hlen, ← List.length_map θ]
    refine elemDim_le_of_sum_quasiKernel (fun y hy ↦ ?_) (by rw [← _root_.map_list_sum, hsum])
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; exact θ.mem_quasiKernel_iff.mp (hlQ u hu)
  have hle2 : elemDim F₁ v ≤ elemDim F₂ (θ v) := by
    obtain ⟨l, hlen, hlQ, hsum⟩ := elemDim_spec F₂ (θ v); rw [← hlen, ← List.length_map θ.symm]
    refine elemDim_le_of_sum_quasiKernel (fun x hx ↦ ?_)
      (by rw [← _root_.map_list_sum, hsum, θ.symm_apply_apply])
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact θ.symm.mem_quasiKernel_iff.mp (hlQ y hy)
  exact le_antisymm hle1 hle2

/-- Subadditivity of element dimension under addition. -/
theorem elemDim_add_le (u v : V) : elemDim F (u + v) ≤ elemDim F u + elemDim F v := by
  obtain ⟨lu, hlu_len, hluQ, hlu_sum⟩ := elemDim_spec F u
  obtain ⟨lv, hlv_len, hlvQ, hlv_sum⟩ := elemDim_spec F v
  rw [← hlu_len, ← hlv_len, ← List.length_append]
  exact elemDim_le_of_sum_quasiKernel (fun x hx ↦ (List.mem_append.mp hx).elim (hluQ x) (hlvQ x))
    (by rw [List.sum_append, hlu_sum, hlv_sum])

/-- Subadditivity of element dimension over finite sums. -/
theorem elemDim_sum_le {ι : Type*} (s : Finset ι) (f : ι → V) :
    elemDim F (∑ i ∈ s, f i) ≤ ∑ i ∈ s, elemDim F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (elemDim_add_le (f i) _).trans (Nat.add_le_add_left ih _)

private theorem elemDim_list_linearIndependent {v : V} {l : List V}
    (hlen : l.length = elemDim F v) (hlQ : ∀ u ∈ l, u ∈ quasiKernel F V) (hsum : l.sum = v) :
    ScalarLinearIndependent F (fun i : Fin l.length ↦ l[i]) := by
  classical
  rw [scalarLinearIndependent_iff]
  refine ⟨fun i ↦ hlQ l[i] (List.getElem_mem ..), fun c hc ↦ ?_⟩
  by_contra hc0; obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hc0
  have hsum_v : ∑ i : Fin l.length, l[i] = v := by simpa [Fin.sum_univ_getElem] using hsum
  have hci₀_eq : l[i₀] =
      ∑ i ∈ Finset.univ.erase i₀, ScalarGroup.signConj ((c i₀)⁻¹ * c i) • l[i] := by
    have hc_split : c i₀ • l[i₀] + ∑ i ∈ Finset.univ.erase i₀, c i • l[i] = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun i ↦ c i • l[i]) (Finset.mem_univ i₀)]
      rwa [Finsupp.sum_fintype c (fun i α ↦ α • l[i]) (fun _ ↦ zero_smul _)] at hc
    calc
      l[i₀] = (c i₀)⁻¹ • (c i₀ • l[i₀]) := (inv_smul_smul hi₀ _).symm
      _ = -((c i₀)⁻¹ • ∑ i ∈ Finset.univ.erase i₀, c i • l[i]) := by
        rw [eq_neg_of_add_eq_zero_left hc_split, smul_neg]
      _ = ∑ i ∈ Finset.univ.erase i₀, ScalarGroup.signConj ((c i₀)⁻¹ * c i) • l[i] := by
        rw [smul_finset_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_smul, signConj_smul]
  let g : Fin l.length → V :=
    fun i ↦ addAt F l[i] (1 : F) (ScalarGroup.signConj ((c i₀)⁻¹ * c i)) • l[i]
  let l' : List V := (Finset.univ.erase i₀).toList.map g
  have hl'Q : ∀ u ∈ l', u ∈ quasiKernel F V := fun u hu ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact smul_mem_quasiKernel (hlQ l[i] (List.getElem_mem ..)) _
  have hl'sum : l'.sum = v := by
    rw [Finset.sum_map_toList]
    calc
      ∑ i ∈ Finset.univ.erase i₀, g i
          = (∑ i ∈ Finset.univ.erase i₀, l[i]) +
            ∑ i ∈ Finset.univ.erase i₀, ScalarGroup.signConj ((c i₀)⁻¹ * c i) • l[i] := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp [g]; rw [addAt_smul_eq_add (hlQ _ (List.getElem_mem ..)), one_smul]
      _ = v := by
        rw [← hci₀_eq, add_comm,
          Finset.add_sum_erase Finset.univ (fun i ↦ l[i]) (Finset.mem_univ i₀), hsum_v]
  have hle : elemDim F v ≤ l'.length := elemDim_le_of_sum_quasiKernel hl'Q hl'sum
  have hlt : l'.length < l.length := by
    rw [List.length_map, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_fin]; exact Nat.sub_lt (Fin.pos i₀) Nat.one_pos
  omega

private theorem isScalarBasis_finset_span {Θ : Finset V}
    (hΘ : ScalarLinearIndependent F (Subtype.val : Θ → V))
    (W : NearSubspace F V) (hW : W = NearSubspace.span F (Θ : Set V))
    (hqW : ∀ q : Θ, (q : V) ∈ W) :
    IsScalarBasis F (fun q : Θ ↦ (⟨(q : V), hqW q⟩ : W)) := by
  let b : Θ → W := fun q ↦ ⟨(q : V), hqW q⟩
  rw [isScalarBasis_iff, scalarLinearIndependent_iff]
  refine ⟨⟨fun q ↦ (NearSubspace.mem_quasiKernel_coe_iff W).mpr (hΘ.mem_quasiKernel q),
    fun c hc ↦ hΘ.eq_zero_of_sum_eq_zero
      (by simpa [Finsupp.sum, b] using congrArg Subtype.val hc)⟩,
    le_antisymm le_top fun w _ ↦ ?_⟩
  obtain ⟨c, hc⟩ :=
    (mem_span_iff_finsupp (fun x hx ↦ hΘ.mem_quasiKernel ⟨x, hx⟩)).mp
      (hW ▸ w.property : (w : V) ∈ _)
  have hcw : c.sum (fun q α ↦ α • b q) = w := Subtype.ext (by simpa [Finsupp.sum, b] using hc)
  rw [← hcw, Finsupp.sum]
  exact sum_mem fun q _ ↦
    (NearSubspace.span F (Set.range b)).smul_mem (c q) (NearSubspace.subset_span ⟨q, rfl⟩)

/-- **Single-element minimal quasi-kernel decomposition theorem**: every vector `v : V` decomposes
as `v = ∑ q ∈ Θ, q` of `elemDim F v` nonzero quasi-kernel vectors whose one-dimensional spans are
`iSupIndep`, span `NearSubspace.span F {v}`, and form an internal direct sum of
`NearSubspace.span F {v}`. -/
theorem exists_finset_quasiKernel_sum_span_directSum (v : V) :
    ∃ Θ : Finset V, (∀ q ∈ Θ, q ∈ quasiKernel F V ∧ q ≠ 0) ∧ v = ∑ q ∈ Θ, q ∧
      Θ.card = elemDim F v ∧ iSupIndep (fun q : Θ ↦ NearSubspace.span F {(q : V)}) ∧
      (⨆ q : Θ, NearSubspace.span F {(q : V)}) = NearSubspace.span F {v} ∧
      ∀ [DecidableEq Θ], DirectSum.IsInternal (fun q : Θ ↦
        (NearSubspace.span F {(q : V)}).comap (NearSubspace.span F {v}).subtypeHom) := by
  classical
  obtain ⟨l, hlen, hlQ, hsum⟩ := elemDim_spec F v
  let q : Fin l.length → V := fun i ↦ l[i]
  have hq_ind := elemDim_list_linearIndependent hlen hlQ hsum
  let Θ : Finset V := Finset.univ.image q
  have hΘ_prop : ∀ x ∈ Θ, x ∈ quasiKernel F V ∧ x ≠ 0 := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨hq_ind.mem_quasiKernel i, hq_ind.ne_zero i⟩
  have hΘ_sum : v = ∑ x ∈ Θ, x := by
    rw [Finset.sum_image (fun i _ j _ hij ↦ hq_ind.injective hij)]
    simpa [q, Fin.sum_univ_getElem] using hsum.symm
  have hΘ_card : Θ.card = elemDim F v := by
    rw [Finset.card_image_of_injective _ hq_ind.injective, Finset.card_fin, hlen]
  have hrange : Set.range q = (Θ : Set V) := by ext x; simp [Θ]
  have hΘ_ind : ScalarLinearIndependent F (Subtype.val : Θ → V) :=
    (scalarLinearIndepOn_iff F).mp (hrange ▸ hq_ind.scalarLinearIndepOn_range)
  let U : NearSubspace F V := NearSubspace.span F (Θ : Set V)
  let W : NearSubspace F V := NearSubspace.span F {v}
  have hWU : W ≤ U := NearSubspace.span_le.mpr (Set.singleton_subset_iff.mpr
    (hΘ_sum ▸ sum_mem fun x hx ↦ NearSubspace.subset_span hx))
  let bU : Θ → U := fun x ↦ ⟨(x : V), NearSubspace.subset_span x.property⟩
  have hbU : IsScalarBasis F bU :=
    isScalarBasis_finset_span hΘ_ind U rfl fun x ↦ NearSubspace.subset_span x.property
  have hW_le : nearDim F W ≤ (elemDim F v : Cardinal) := by
    have hU_dim : nearDim F U = (elemDim F v : Cardinal) := by
      rw [← hbU.mk_eq_nearDim, Cardinal.mk_fintype, Fintype.card_coe, hΘ_card]
    exact hU_dim ▸ nearDim_le_of_le hWU
  rw [nearDim_def] at hW_le
  let BW := Classical.choose (exists_scalarBasis F W)
  have hBW : IsScalarBasis F (Subtype.val : BW → W) :=
    Classical.choose_spec (exists_scalarBasis F W)
  have hBW_fin : Finite BW :=
    Cardinal.mk_lt_aleph0_iff.mp (hW_le.trans_lt Cardinal.natCast_lt_aleph0)
  let _ : Fintype BW := Fintype.ofFinite BW
  have hBW_card_le : Fintype.card BW ≤ elemDim F v := by
    rw [Cardinal.mk_fintype] at hW_le; exact Nat.cast_le.mp hW_le
  have hBW_card_ge : elemDim F v ≤ Fintype.card BW := by
    let vW : W := ⟨v, NearSubspace.subset_span rfl⟩
    have hvW : vW ∈ NearSubspace.span F (BW : Set W) := by
      rw [← Subtype.range_coe (s := BW), hBW.span_eq_top]; exact NearSubspace.mem_top _
    obtain ⟨c, hc⟩ := (mem_span_iff_finsupp (fun x hx ↦ hBW.mem_quasiKernel ⟨x, hx⟩)).mp hvW
    let lBW : List V := c.support.toList.map (fun b ↦ c b • ((b : W) : V))
    have hlBW_Q : ∀ u ∈ lBW, u ∈ quasiKernel F V := fun _ hu ↦ by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
      exact smul_mem_quasiKernel
        ((NearSubspace.mem_quasiKernel_coe_iff W).mp (hBW.mem_quasiKernel b)) _
    have hlBW_sum : lBW.sum = v := by
      rw [Finset.sum_map_toList]; simpa [Finsupp.sum, vW] using congrArg Subtype.val hc
    exact (elemDim_le_of_sum_quasiKernel hlBW_Q hlBW_sum).trans
      (by rw [List.length_map, Finset.length_toList]; exact Finset.card_le_univ _)
  have hBW_card : Fintype.card BW = elemDim F v := le_antisymm hBW_card_le hBW_card_ge
  have hW_eq_U : W = U := by
    by_contra hne
    obtain ⟨q₀, hq₀Θ, hq₀W⟩ := Set.not_subset.mp
      fun hsub ↦ hne (le_antisymm hWU (NearSubspace.span_le.mpr hsub))
    let g : BW → U := fun b ↦ ⟨(b : W).val, hWU (b : W).property⟩
    have hg_ind : ScalarLinearIndependent F g := by
      rw [scalarLinearIndependent_iff]
      refine ⟨fun b ↦ (NearSubspace.mem_quasiKernel_coe_iff U).mpr
        ((NearSubspace.mem_quasiKernel_coe_iff W).mp (hBW.mem_quasiKernel b)), fun c hc ↦ ?_⟩
      exact hBW.scalarLinearIndependent.eq_zero_of_sum_eq_zero
        (Subtype.ext (by simpa [Finsupp.sum, g] using congrArg Subtype.val hc))
    let q₀U : U := ⟨q₀, NearSubspace.subset_span hq₀Θ⟩
    have hq₀U_Q : q₀U ∈ quasiKernel F U :=
      (NearSubspace.mem_quasiKernel_coe_iff U).mpr (hΘ_prop q₀ hq₀Θ).1
    have hq₀U_notMem : q₀U ∉ NearSubspace.span F (Set.range g) := by
      intro hmem
      have hleW : NearSubspace.span F (Set.range g) ≤ W.comap U.subtypeHom :=
        NearSubspace.span_le.mpr (by
          rintro _ ⟨b, rfl⟩
          rw [SetLike.mem_coe, NearSubspace.mem_comap, NearSubspace.subtypeHom_apply]
          exact (b : W).property)
      have hqW := (NearSubspace.mem_comap _ _).mp (hleW hmem)
      rw [NearSubspace.subtypeHom_apply] at hqW; exact hq₀W hqW
    have hins := (hg_ind.scalarLinearIndepOn_range).insert hq₀U_Q hq₀U_notMem
    let f : Option BW → ↥(Insert.insert q₀U (Set.range g)) := fun
      | none => ⟨q₀U, Set.mem_insert q₀U _⟩
      | some b => ⟨g b, Set.mem_insert_of_mem q₀U ⟨b, rfl⟩⟩
    have hf_inj : Function.Injective f := by
      rintro (a₁ | a₁) (a₂ | a₂) h
      · rfl
      · exact absurd (by simpa [f] using (congrArg Subtype.val h).symm)
          fun hmem ↦ hq₀U_notMem (NearSubspace.subset_span ⟨a₂, hmem⟩)
      · exact absurd (by simpa [f] using congrArg Subtype.val h)
          fun hmem ↦ hq₀U_notMem (NearSubspace.subset_span ⟨a₁, hmem⟩)
      · exact congrArg some (hg_ind.injective (congrArg Subtype.val h))
    have hle_opt :=
      (((scalarLinearIndepOn_iff F).mp hins).comp_injective hf_inj).card_le_of_span_eq_top
        hbU.mem_quasiKernel hbU.span_eq_top
    rw [Fintype.card_option, Fintype.card_coe, hBW_card, hΘ_card] at hle_opt; omega
  refine ⟨Θ, hΘ_prop, hΘ_sum, hΘ_card, hΘ_ind.iSupIndep_span, ?_, fun [DecidableEq Θ] ↦ ?_⟩
  · refine le_antisymm
      (iSup_le fun x ↦ (NearSubspace.span_mono (Set.singleton_subset_iff.mpr x.property)).trans
        (le_of_eq hW_eq_U.symm)) ?_
    have hU_le : U ≤ ⨆ q : Θ, NearSubspace.span F {(q : V)} := NearSubspace.span_le.mpr
      fun x hx ↦ le_iSup (fun y : Θ ↦ NearSubspace.span F {(y : V)}) ⟨x, hx⟩
        (NearSubspace.subset_span rfl)
    exact (le_of_eq hW_eq_U).trans hU_le
  · have hqW : ∀ q : Θ, (q : V) ∈ W := fun q ↦ hW_eq_U ▸ NearSubspace.subset_span q.property
    let bW' : Θ → W := fun q ↦ ⟨(q : V), hqW q⟩
    have hbW' := isScalarBasis_finset_span hΘ_ind W hW_eq_U hqW
    have hfun : (fun q : Θ ↦ (NearSubspace.span F {(q : V)}).comap W.subtypeHom) =
        (fun q : Θ ↦ NearSubspace.span F {bW' q}) :=
      funext fun q ↦ NearSubspace.comap_subtypeHom_span_singleton W (hΘ_prop q q.property).1 (hqW q)
    rw [hfun]; exact hbW'.directSum_isInternal_span

/-- For every vector `v : V`, its element dimension equals the dimension of `span F {v}`. -/
theorem elemDim_eq_nearDim_span (v : V) :
    (elemDim F v : Cardinal) = nearDim F (NearSubspace.span F {v}) := by
  classical
  obtain ⟨Θ, hΘ_prop, _, hΘ_card, _, hsup, hInt⟩ :=
    exists_finset_quasiKernel_sum_span_directSum (F := F) v
  let W := NearSubspace.span F {v}
  have hqW : ∀ q : Θ, (q : V) ∈ W := fun q ↦
    (hsup ▸ le_iSup (fun y : Θ ↦ NearSubspace.span F {(y : V)}) q)
      (NearSubspace.subset_span rfl)
  let bW : Θ → W := fun q ↦ ⟨(q : V), hqW q⟩
  have hbW : IsScalarBasis F bW := by
    rw [isScalarBasis_iff, scalarLinearIndependent_iff]
    refine ⟨⟨fun q ↦ (NearSubspace.mem_quasiKernel_coe_iff W).mpr (hΘ_prop q q.property).1,
      fun c hc ↦ ?_⟩, le_antisymm le_top fun w _ ↦ ?_⟩
    · let S : Θ → NearSubspace F W :=
        fun q ↦ (NearSubspace.span F {(q : V)}).comap W.subtypeHom
      have hmemS : ∀ q : Θ, c q • bW q ∈ S q := fun q ↦ by
        rw [NearSubspace.mem_comap, NearSubspace.subtypeHom_apply, NearSubspace.coe_smul]
        exact (NearSubspace.span F {(q : V)}).smul_mem (c q) (NearSubspace.subset_span rfl)
      let z : DirectSum Θ (fun q ↦ ↥(S q)) :=
        ∑ q ∈ c.support, DirectSum.of (fun q ↦ ↥(S q)) q ⟨c q • bW q, hmemS q⟩
      have hz : DirectSum.coeAddMonoidHom S z = 0 := by
        rw [_root_.map_sum]
        exact (Finset.sum_congr rfl fun q _ ↦ DirectSum.coeAddMonoidHom_of _ _ _).trans hc
      have hz0 := (hInt).1 (hz.trans (map_zero _).symm)
      ext q
      have hzq : (z q : W) = c q • bW q := by
        dsimp [z]; rw [DFinsupp.finsetSum_apply, coe_finset_sum (S q)]
        by_cases hq : q ∈ c.support
        · rw [Finset.sum_eq_single q
            (fun i _ hiq ↦ by simp [DirectSum.of_eq_of_ne _ _ _ hiq.symm])
            (fun h ↦ absurd hq h), DirectSum.of_eq_same]
        · have hzero : ∀ i ∈ c.support,
              ((DirectSum.of (fun j ↦ ↥(S j)) i ⟨c i • bW i, hmemS i⟩ q : S q) : W) = 0 := by
            intro i hi; have hqi : q ≠ i := fun h ↦ hq (h ▸ hi)
            rw [DirectSum.of_eq_of_ne (β := fun j ↦ ↥(S j)) i q _ hqi]; rfl
          rw [Finset.sum_eq_zero hzero, Finsupp.notMem_support_iff.mp hq, NearVectorSpace.zero_smul]
      have hq0 : (z q : W) = 0 := congrArg Subtype.val (congrArg (fun d : DirectSum Θ _ ↦ d q) hz0)
      have hval : c q • (q : V) = 0 := congrArg Subtype.val (hzq.symm.trans hq0)
      exact (smul_eq_zero_iff.mp hval).resolve_right (hΘ_prop q q.property).2
    · obtain ⟨z, rfl⟩ := (hInt).2 w
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
      refine sum_mem fun q _ ↦ ?_
      have hmem : ((z q : W) : V) ∈ NearSubspace.span F {(q : V)} := by
        simpa [NearSubspace.subtypeHom_apply] using (NearSubspace.mem_comap _ _).mp (z q).property
      obtain ⟨α, hα⟩ := (mem_span_singleton_iff (hΘ_prop q q.property).1).mp hmem
      have hzq : (fun i (x : ↥((NearSubspace.span F {(i : V)}).comap W.subtypeHom)) ↦ (x : W))
          q (z q) = α • bW q := Subtype.ext hα.symm
      rw [hzq]; exact (NearSubspace.span F _).smul_mem α (NearSubspace.subset_span ⟨q, rfl⟩)
  change (elemDim F v : Cardinal) = nearDim F W
  rw [← hbW.mk_eq_nearDim, Cardinal.mk_fintype, Fintype.card_coe, hΘ_card]

/-- Element dimension is preserved under inclusion of a near-subspace `W ≤ V`. -/
theorem elemDim_coe (W : NearSubspace F V) (w : W) : elemDim F (w : V) = elemDim F w := by
  let U_W := NearSubspace.span F {w}; let U_V := NearSubspace.span F {(w : V)}
  have hle : U_W ≤ U_V.comap W.subtypeHom := NearSubspace.span_le.mpr
    (Set.singleton_subset_iff.mpr (NearSubspace.mem_comap _ _ |>.mpr
      (by simpa [NearSubspace.subtypeHom_apply] using NearSubspace.subset_span rfl)))
  have hmemV : ∀ x : U_W, ((x : W) : V) ∈ U_V := fun x ↦ by
    simpa [NearSubspace.subtypeHom_apply] using (NearSubspace.mem_comap _ _).mp (hle x.property)
  have hsurj : ∀ y ∈ (NearSubspace.span F {(w : V)}).toAddSubgroup,
      ∃ x : W, x ∈ U_W ∧ (x : V) = y := by
    intro y hy; rw [NearSubspace.toAddSubgroup_span] at hy
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨α, u, hu, rfl⟩ := hz; rw [Set.mem_singleton_iff.mp hu]
      exact ⟨α • w, U_W.smul_mem α (NearSubspace.subset_span rfl), rfl⟩
    | zero => exact ⟨0, U_W.zero_mem, rfl⟩
    | add a b _ _ iha ihb =>
      obtain ⟨xa, hxa, ha⟩ := iha; obtain ⟨xb, hxb, hb⟩ := ihb
      exact ⟨xa + xb, U_W.add_mem hxa hxb, by simp [ha, hb]⟩
    | neg a _ iha =>
      obtain ⟨xa, hxa, ha⟩ := iha; exact ⟨-xa, U_W.neg_mem hxa, by simp [ha]⟩
  let θ : NearVectorSpaceLinearEquiv F U_W U_V :=
    { toFun := fun x ↦ ⟨(x : W).val, hmemV x⟩
      invFun := fun y ↦ ⟨(hsurj y.val y.property).choose, (hsurj y.val y.property).choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (hsurj (x : W).val (hmemV x)).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext (hsurj y.val y.property).choose_spec.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcard : (elemDim F w : Cardinal) = (elemDim F (w : V) : Cardinal) := by
    rw [elemDim_eq_nearDim_span, elemDim_eq_nearDim_span, nearDim_eq_of_equiv θ]
  exact (Nat.cast_inj.mp hcard).symm

/-- **Additivity of element dimension across regular decompositions**: for any regular
decomposition family `W : ι → NearSubspace F V`, the element dimension of an internal direct sum
equals the sum of the element dimensions of its components. -/
theorem elemDim_directSum_of_isRegularDecompFamily {ι : Type*} [DecidableEq ι] [DecidableEq V]
    {W : ι → NearSubspace F V} (hW : IsRegularDecompFamily F W)
    (x : DirectSum ι (fun i ↦ ↥(W i))) :
    elemDim F (DirectSum.coeAddMonoidHom W x) = ∑ i ∈ x.support, elemDim F (x i : V) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
    exact elemDim_sum_le x.support (fun i ↦ (x i : V))
  · obtain ⟨l, hlen, hlQ, hsum⟩ := elemDim_spec F (DirectSum.coeAddMonoidHom W x)
    have hlnz : ∀ k : Fin l.length, l[k] ≠ 0 :=
      (elemDim_list_linearIndependent hlen hlQ hsum).ne_zero
    obtain ⟨e, he⟩ := isRegularDecompFamily_equiv_compatClass hW
    let idx : Fin l.length → ι := fun k ↦
      e.symm (Quotient.mk (compatibleSetoid F V) ⟨l[k], hlQ l[k] (List.getElem_mem ..), hlnz k⟩)
    have hmem : ∀ k : Fin l.length, l[k] ∈ W (idx k) := fun k ↦ by
      rw [he (idx k), e.apply_symm_apply]
      exact mem_compatClassSubspace_of_mk_eq (hlQ l[k] (List.getElem_mem ..)) (hlnz k) rfl
    let y : DirectSum ι (fun i ↦ ↥(W i)) :=
      ∑ k : Fin l.length, DirectSum.of (fun i ↦ ↥(W i)) (idx k) ⟨l[k], hmem k⟩
    have hyx : y = x := ((isRegularDecompFamily_def F W).mp hW).2.1 <| by
      rw [_root_.map_sum]
      calc
        ∑ k : Fin l.length, DirectSum.coeAddMonoidHom W
            (DirectSum.of (fun i ↦ ↥(W i)) (idx k) ⟨l[k], hmem k⟩) = ∑ k : Fin l.length, l[k] :=
          Finset.sum_congr rfl fun k _ ↦ DirectSum.coeAddMonoidHom_of _ _ _
        _ = DirectSum.coeAddMonoidHom W x := by simpa [Fin.sum_univ_getElem] using hsum
    have hcomp : ∀ i : ι, elemDim F (x i : V) ≤ (Finset.univ.filter (fun k ↦ idx k = i)).card := by
      intro i; let fib := Finset.univ.filter (fun k : Fin l.length ↦ idx k = i)
      let lf : List V := fib.toList.map (fun k ↦ l[k])
      have hlfQ : ∀ u ∈ lf, u ∈ quasiKernel F V := by
        rintro u hu; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; exact hlQ l[k] (List.getElem_mem ..)
      have hxi : (x i : V) = (y i : V) :=
        congrArg Subtype.val (congrArg (fun d : DirectSum ι _ ↦ d i) hyx.symm)
      have hlfsum : lf.sum = (x i : V) := by
        rw [Finset.sum_map_toList, hxi, DFinsupp.finsetSum_apply, coe_finset_sum (W i)]
        calc
          ∑ k ∈ fib, l[k]
              = ∑ k : Fin l.length, if idx k = i then l[k] else 0 := Finset.sum_filter _ _
          _ = ∑ k : Fin l.length,
                ((DirectSum.of (fun j ↦ ↥(W j)) (idx k) ⟨l[k], hmem k⟩) i : V) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hki : idx k = i
            · subst hki; simp [DirectSum.of_eq_same]
            · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hki), hki]
      calc
        elemDim F (x i : V) ≤ lf.length := elemDim_le_of_sum_quasiKernel hlfQ hlfsum
        _ = fib.card := by rw [List.length_map, Finset.length_toList]
    calc
      ∑ i ∈ x.support, elemDim F (x i : V)
          ≤ ∑ i ∈ x.support, (Finset.univ.filter (fun k : Fin l.length ↦ idx k = i)).card :=
        Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = (x.support.biUnion
            (fun i ↦ Finset.univ.filter (fun k : Fin l.length ↦ idx k = i))).card :=
        (Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦
          hne ((Finset.mem_filter.mp hk₁).2.symm.trans (Finset.mem_filter.mp hk₂).2)).symm
      _ ≤ (Finset.univ : Finset (Fin l.length)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = elemDim F (DirectSum.coeAddMonoidHom W x) := by rw [Finset.card_fin, hlen]

end ElementDimension

/-! ### 5. Concrete witness on `CubicTwistZMod5` -/

section CubicTwistZMod5Witness

open scoped Cardinal

local instance instFactPrimeFiveDim : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The non-regular left near-vector space `CubicTwistZMod5` over `ZMod 5` has dimension `2`. -/
theorem nearDim_cubicTwistZMod5 : nearDim (ZMod 5) CubicTwistZMod5 = 2 := by
  let b : Fin 2 → CubicTwistZMod5 := fun i ↦ if i = 0 then ⟨1, 0⟩ else ⟨0, 1⟩
  have hb : IsScalarBasis (ZMod 5) b := by
    rw [isScalarBasis_iff, scalarLinearIndependent_iff]
    refine ⟨⟨fun i ↦ ?_, fun c hc ↦ ?_⟩, le_antisymm le_top fun v _ ↦ ?_⟩
    · fin_cases i <;> rw [mem_quasiKernel_cubicTwistZMod5_iff] <;> simp [b]
    · have hsum := hc
      rw [Finsupp.sum_fintype c (fun i α ↦ α • b i) (fun _ ↦ NearVectorSpace.zero_smul _),
        Fin.sum_univ_two] at hsum
      have hfst : c 0 = 0 := by simpa [b] using congrArg CubicTwistZMod5.fst hsum
      have hsnd3 : (c 1) ^ 3 = 0 := by simpa [b] using congrArg CubicTwistZMod5.snd hsum
      have hsnd : c 1 = 0 := (by decide : ∀ a : ZMod 5, a ^ 3 = 0 → a = 0) (c 1) hsnd3
      ext i; fin_cases i <;> assumption
    · have hv : v = v.fst • b 0 + (v.snd ^ 3) • b 1 := by
        ext <;> simp [b, (by decide : ∀ a : ZMod 5, (a ^ 3) ^ 3 = a)]
      rw [hv]
      exact (NearSubspace.span _ _).add_mem
        ((NearSubspace.span _ _).smul_mem v.fst (NearSubspace.subset_span ⟨0, rfl⟩))
        ((NearSubspace.span _ _).smul_mem (v.snd ^ 3) (NearSubspace.subset_span ⟨1, rfl⟩))
  simpa using hb.mk_eq_nearDim.symm

/-- The vector `⟨1, 1⟩` in `CubicTwistZMod5` has element dimension `2`. -/
theorem elemDim_cubicTwistZMod5_one_one :
    elemDim (ZMod 5) (⟨1, 1⟩ : CubicTwistZMod5) = 2 := by
  have hle : elemDim (ZMod 5) (⟨1, 1⟩ : CubicTwistZMod5) ≤ 2 := by
    refine elemDim_le_of_sum_quasiKernel (l := [⟨1, 0⟩, ⟨0, 1⟩]) (fun u hu ↦ ?_)
      (by ext <;> simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> rw [mem_quasiKernel_cubicTwistZMod5_iff] <;> simp
  have hne0 : elemDim (ZMod 5) (⟨1, 1⟩ : CubicTwistZMod5) ≠ 0 := fun h ↦
    (by decide : (1 : ZMod 5) ≠ 0) (congrArg CubicTwistZMod5.fst (elemDim_eq_zero_iff.mp h))
  have hne1 : elemDim (ZMod 5) (⟨1, 1⟩ : CubicTwistZMod5) ≠ 1 := by
    intro h; have hq := (elemDim_eq_one_iff.mp h).1; rw [mem_quasiKernel_cubicTwistZMod5_iff] at hq
    exact (by decide : ¬((1 : ZMod 5) = 0 ∨ (1 : ZMod 5) = 0)) hq
  omega

end CubicTwistZMod5Witness

end NearVectorSpace
