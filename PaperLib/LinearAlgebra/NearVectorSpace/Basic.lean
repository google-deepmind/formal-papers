module

public import PaperLib.LinearAlgebra.NearVectorSpace.ScalarGroup
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel

/-!
# Left Near-Vector Spaces, Induced Near-Fields, and André's Subspace Theorem

Foundational theory of left near-vector spaces over a scalar group, André's induced near-field
addition on quasi-kernel vectors, and near-subspaces under standard Lean axioms:

1. **Quasi-kernel and left near-vector spaces (`NearVectorSpace.quasiKernel`, `NearVectorSpace`)**:
   the quasi-kernel $Q(V) = \{v \in V \mid \forall \alpha, \beta \in F,\; \exists \gamma \in F,\;
   \alpha \cdot v + \beta \cdot v = \gamma \cdot v\}$, the `NearVectorSpace F V` typeclass over a
   `ScalarGroup F`, scalar-action laws (zero, negation, subtraction, finite sums, zero-product
   dichotomy, left/right cancellation, inversion laws), quasi-kernel invariance under scaling and
   negation, finite-sum generation by $Q(V)$, and canonical constructors `NearVectorSpace.ofModule`
   (from any `Module D V` over a `DivisionRing D`) and `NearVectorSpace.ofSubsingleton` /
   `NearVectorSpace.instSubsingleton`.
2. **Induced addition and André's induced near-field (`NearVectorSpace.addAt`,
   `NearVectorSpace.InducedNearField`)**: for $u \in Q(V) \setminus \{0\}$, the induced scalar
   addition $+_u$ characterized by $(\alpha +_u \beta) \cdot u = \alpha \cdot u + \beta \cdot u$,
   its associativity, commutativity, additive identity `0`, negation by `ScalarGroup.signConj`,
   left distributivity, and scaling formula
   $\alpha +_{\lambda \cdot u} \beta = ((\alpha \lambda) +_u (\beta \lambda)) \lambda^{-1}$; the
   bundled wrapper `NearVectorSpace.InducedNearField F u hu hu0` carrying canonical `GroupWithZero`
   and `LeftNearField` instances together with its multiplicative equivalence to `F`.
3. **Near-subspaces and André's Subspace Theorem (`NearSubspace`)**: additive subgroups closed
   under scalar multiplication, carrying `SetLike`, `AddSubgroupClass`, `SMulMemClass`,
   `CompleteLattice`, and `NearSubspace.span`; André's Subspace Theorem
   `NearSubspace.closure_inter_quasiKernel` showing $\langle W \cap Q(V) \rangle = W$, inducing
   `NearSubspace.instNearVectorSpace : NearVectorSpace F W` with `NearSubspace.quasiKernel_coe`
   and `NearSubspace.addAt_coe`.
4. **Nontrivial witness**: realization of `NearVectorSpace.ofModule` on `ℚ × ℚ` over `ℚ`,
   evaluation of induced addition, and a proper nontrivial near-subspace.

## Main declarations

* `NearVectorSpace.quasiKernel`, `NearVectorSpace.quasiKernel_def`,
  `NearVectorSpace.mem_quasiKernel_iff`
* `NearVectorSpace`, `NearVectorSpace.smul_zero`, `NearVectorSpace.smul_neg`,
  `NearVectorSpace.smul_sub`, `NearVectorSpace.smul_finset_sum`,
  `NearVectorSpace.smul_eq_zero_iff`, `NearVectorSpace.smul_ne_zero`,
  `NearVectorSpace.smul_left_cancel`, `NearVectorSpace.smul_right_cancel`,
  `NearVectorSpace.inv_smul_smul`, `NearVectorSpace.smul_inv_smul`,
  `NearVectorSpace.inv_smul_eq_iff`, `NearVectorSpace.smul_eq_iff_eq_inv_smul`
* `NearVectorSpace.zero_mem_quasiKernel`, `NearVectorSpace.smul_mem_quasiKernel`,
  `NearVectorSpace.neg_mem_quasiKernel`, `NearVectorSpace.exists_list_sum_quasiKernel`,
  `NearVectorSpace.quasiKernel_eq_univ_of_module`, `NearVectorSpace.ofModule`,
  `NearVectorSpace.ofSubsingleton`, `NearVectorSpace.instSubsingleton`
* `NearVectorSpace.addAt`, `NearVectorSpace.addAt_spec`, `NearVectorSpace.addAt_eq_iff`,
  `NearVectorSpace.addAt_assoc`, `NearVectorSpace.addAt_comm`, `NearVectorSpace.zero_addAt`,
  `NearVectorSpace.addAt_zero`, `NearVectorSpace.signConj_addAt_self`,
  `NearVectorSpace.addAt_signConj_self`, `NearVectorSpace.mul_addAt`, `NearVectorSpace.addAt_smul`
* `NearVectorSpace.InducedNearField`, `NearVectorSpace.InducedNearField.equiv`,
  `NearVectorSpace.InducedNearField.mulEquiv`,
  `NearVectorSpace.InducedNearField.instGroupWithZero`,
  `NearVectorSpace.InducedNearField.instAddCommGroup`,
  `NearVectorSpace.InducedNearField.instLeftNearField`
* `NearSubspace`, `NearSubspace.span`, `NearSubspace.closure_inter_quasiKernel`,
  `NearSubspace.instNearVectorSpace`, `NearSubspace.quasiKernel_coe`,
  `NearSubspace.mem_quasiKernel_coe_iff`, `NearSubspace.addAt_coe`
* `NearVectorSpace.ratProd`, `NearVectorSpace.ratProd_addAt`

## References

* Leandro Boonzaaier, Sophie Marques, Daniella Moore, *Distributive decomposition of near-vector
  spaces*, arXiv:2407.17134 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Quasi-kernel and left near-vector spaces -/

/-- The quasi-kernel `Q(V)` of an additive structure `V` with scalar action by `F`: the set of
vectors `v : V` satisfying `∀ α β : F, ∃ γ : F, α • v + β • v = γ • v`. -/
def NearVectorSpace.quasiKernel (F : Type*) (V : Type*) [Add V] [SMul F V] : Set V :=
  {v | ∀ α β : F, ∃ γ : F, α • v + β • v = γ • v}

/-- Definitional expansion of `NearVectorSpace.quasiKernel`. -/
theorem NearVectorSpace.quasiKernel_def (F : Type*) (V : Type*) [Add V] [SMul F V] :
    NearVectorSpace.quasiKernel F V = {v | ∀ α β : F, ∃ γ : F, α • v + β • v = γ • v} := by
  rfl

/-- Elementwise characterization of `NearVectorSpace.quasiKernel`. -/
@[simp, grind =]
theorem NearVectorSpace.mem_quasiKernel_iff {F V : Type*} [Add V] [SMul F V] {v : V} :
    v ∈ NearVectorSpace.quasiKernel F V ↔ ∀ α β : F, ∃ γ : F, α • v + β • v = γ • v :=
  Iff.rfl

/-- A left near-vector space over a scalar group `F`: an abelian group `(V, +, 0, -)` equipped
with a scalar action `F × V → V` that is associative, unital, left-distributive over addition,
preserves `0` and the central sign involution `ScalarGroup.signElem • v = -v`, acts freely on
nonzero vectors, and whose quasi-kernel generates `V` as an additive subgroup. -/
class NearVectorSpace (F : Type*) (V : Type*) [ScalarGroup F] [AddCommGroup V] [SMul F V] :
    Prop where
  /-- Scalar multiplication by `1 : F` fixes every vector. -/
  one_smul : ∀ v : V, (1 : F) • v = v
  /-- Scalar multiplication is associative with multiplication in `F`. -/
  mul_smul : ∀ (α β : F) (v : V), (α * β) • v = α • (β • v)
  /-- Scalar multiplication distributes from the left over vector addition. -/
  smul_add : ∀ (α : F) (u v : V), α • (u + v) = α • u + α • v
  /-- Scalar multiplication by `0 : F` vanishes on every vector. -/
  zero_smul : ∀ v : V, (0 : F) • v = 0
  /-- Scalar multiplication by the sign involution `ScalarGroup.signElem` negates every vector. -/
  signElem_smul : ∀ v : V, (ScalarGroup.signElem : F) • v = -v
  /-- Scalar multiplication is free on nonzero vectors. -/
  smul_free : ∀ ⦃v : V⦄, v ≠ 0 → ∀ ⦃α β : F⦄, α • v = β • v → α = β
  /-- The quasi-kernel generates `V` as an additive subgroup. -/
  closure_quasiKernel : AddSubgroup.closure (NearVectorSpace.quasiKernel F V) = ⊤

namespace NearVectorSpace

section BasicLaws

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- Scaling the zero vector by any scalar yields `0`. -/
@[simp]
theorem smul_zero (α : F) : α • (0 : V) = 0 := by
  have h : α • (0 : V) + α • (0 : V) = α • (0 : V) := by
    rw [← smul_add, add_zero]
  exact add_left_cancel (h.trans (add_zero (α • (0 : V))).symm)

/-- Scalar multiplication commutes with additive negation in `V`. -/
@[simp]
theorem smul_neg (α : F) (v : V) : α • (-v) = -(α • v) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← smul_add, neg_add_cancel, smul_zero]

/-- Scalar multiplication distributes over subtraction in `V`. -/
theorem smul_sub (α : F) (u v : V) : α • (u - v) = α • u - α • v := by
  rw [sub_eq_add_neg, smul_add, smul_neg, ← sub_eq_add_neg]

/-- Sign conjugation in `F` corresponds to additive negation in `V`. -/
theorem signConj_smul (α : F) (v : V) : ScalarGroup.signConj α • v = -(α • v) := by
  rw [ScalarGroup.signConj_def, mul_smul, signElem_smul]

/-- Scalar multiplication distributes over finite sums in `V`. -/
theorem smul_finset_sum {ι : Type*} (α : F) (s : Finset ι) (f : ι → V) :
    α • ∑ i ∈ s, f i = ∑ i ∈ s, α • f i := by
  let φ : V →+ V :=
    { toFun := (α • ·)
      map_zero' := smul_zero α
      map_add' := smul_add α }
  exact map_sum φ f s

/-- A scalar product `α • v` vanishes if and only if `α = 0` or `v = 0`. -/
@[simp]
theorem smul_eq_zero_iff {α : F} {v : V} : α • v = 0 ↔ α = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_cases hv : v = 0
    · exact Or.inr hv
    · exact Or.inl (smul_free hv (h.trans (zero_smul v).symm))
  · rintro (rfl | rfl)
    · exact zero_smul v
    · exact smul_zero α

/-- A nonzero scalar times a nonzero vector is nonzero. -/
theorem smul_ne_zero {α : F} {v : V} (hα : α ≠ 0) (hv : v ≠ 0) : α • v ≠ 0 :=
  fun h ↦ (smul_eq_zero_iff.mp h).elim hα hv

/-- Left scalar cancellation: if `v ≠ 0` and `α • v = β • v`, then `α = β`. -/
theorem smul_left_cancel {v : V} (hv : v ≠ 0) {α β : F} (h : α • v = β • v) : α = β :=
  smul_free hv h

/-- Right vector cancellation: if `α ≠ 0` and `α • u = α • v`, then `u = v`. -/
theorem smul_right_cancel {α : F} (hα : α ≠ 0) {u v : V} (h : α • u = α • v) : u = v := by
  calc
    u = (1 : F) • u := (one_smul u).symm
    _ = (α⁻¹ * α) • u := by rw [inv_mul_cancel₀ hα]
    _ = α⁻¹ • (α • u) := mul_smul _ _ _
    _ = α⁻¹ • (α • v) := by rw [h]
    _ = (α⁻¹ * α) • v := (mul_smul _ _ _).symm
    _ = (1 : F) • v := by rw [inv_mul_cancel₀ hα]
    _ = v := one_smul v

/-- Scaling by `α` then `α⁻¹` recovers `v` when `α ≠ 0`. -/
theorem inv_smul_smul {α : F} (hα : α ≠ 0) (v : V) : α⁻¹ • (α • v) = v := by
  rw [← mul_smul, inv_mul_cancel₀ hα, one_smul]

/-- Scaling by `α⁻¹` then `α` recovers `v` when `α ≠ 0`. -/
theorem smul_inv_smul {α : F} (hα : α ≠ 0) (v : V) : α • (α⁻¹ • v) = v := by
  rw [← mul_smul, mul_inv_cancel₀ hα, one_smul]

/-- Equivalence between `α⁻¹ • u = v` and `u = α • v` for `α ≠ 0`. -/
theorem inv_smul_eq_iff {α : F} (hα : α ≠ 0) {u v : V} : α⁻¹ • u = v ↔ u = α • v :=
  ⟨fun h ↦ by rw [← h, smul_inv_smul hα], fun h ↦ by rw [h, inv_smul_smul hα]⟩

/-- Equivalence between `α • u = v` and `u = α⁻¹ • v` for `α ≠ 0`. -/
theorem smul_eq_iff_eq_inv_smul {α : F} (hα : α ≠ 0) {u v : V} : α • u = v ↔ u = α⁻¹ • v :=
  ⟨fun h ↦ by rw [← h, inv_smul_smul hα], fun h ↦ by rw [h, smul_inv_smul hα]⟩

/-- The zero vector always belongs to the quasi-kernel. -/
theorem zero_mem_quasiKernel : (0 : V) ∈ quasiKernel F V := by
  intro α β
  exact ⟨0, by simp⟩

/-- The quasi-kernel is invariant under scalar multiplication. -/
theorem smul_mem_quasiKernel {v : V} (hv : v ∈ quasiKernel F V) (lam : F) :
    lam • v ∈ quasiKernel F V := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [zero_smul]
    exact zero_mem_quasiKernel
  · intro α β
    obtain ⟨γ, hγ⟩ := (mem_quasiKernel_iff.mp hv) (α * lam) (β * lam)
    refine ⟨γ * lam⁻¹, ?_⟩
    rw [← mul_smul, ← mul_smul, hγ, ← mul_smul, inv_mul_cancel_right₀ hlam]

/-- The quasi-kernel is closed under additive negation. -/
theorem neg_mem_quasiKernel {v : V} (hv : v ∈ quasiKernel F V) : -v ∈ quasiKernel F V := by
  rw [← signElem_smul (F := F)]
  exact smul_mem_quasiKernel hv ScalarGroup.signElem

private theorem list_map_neg_sum (l : List V) : (l.map (-·)).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

/-- Every vector in a near-vector space is a finite list sum of elements of the quasi-kernel. -/
theorem exists_list_sum_quasiKernel (v : V) :
    ∃ l : List V, (∀ u ∈ l, u ∈ quasiKernel F V) ∧ l.sum = v := by
  have hv : v ∈ AddSubgroup.closure (quasiKernel F V) := by
    rw [closure_quasiKernel]
    trivial
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    exact ⟨[x], fun u hu ↦ by simp only [List.mem_singleton] at hu; exact hu ▸ hx, by simp⟩
  | zero => exact ⟨[], ⟨fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨lx, hlx, rfl⟩ := ihx
    obtain ⟨ly, hly, rfl⟩ := ihy
    exact ⟨lx ++ ly, fun u hu ↦ (List.mem_append.mp hu).elim (hlx u) (hly u), List.sum_append⟩
  | neg x _ ihx =>
    obtain ⟨l, hl, rfl⟩ := ihx
    refine ⟨l.map (-·), fun u hu ↦ ?_, list_map_neg_sum l⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
    exact neg_mem_quasiKernel (hl y hy)

end BasicLaws

section Constructors

/-- In any module over a division ring `D`, the quasi-kernel equals all of `V`. -/
@[simp]
theorem quasiKernel_eq_univ_of_module {D V : Type*} [DivisionRing D] [AddCommGroup V]
    [Module D V] : quasiKernel D V = Set.univ := by
  ext v
  simp only [mem_quasiKernel_iff, Set.mem_univ, iff_true]
  intro α β
  exact ⟨α + β, (_root_.add_smul α β v).symm⟩

/-- Every left module over a division ring `D` is canonically a near-vector space over `D`
(proved as a `theorem` rather than a global `instance` to avoid typeclass diamonds with
`LeftNearField` when `V = D`). -/
theorem ofModule {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] :
    NearVectorSpace D V where
  one_smul := _root_.one_smul D
  mul_smul := SemigroupAction.mul_smul
  smul_add := _root_.smul_add
  zero_smul := _root_.zero_smul D
  signElem_smul v := by rw [LeftNearField.signElem_eq_neg_one, neg_one_smul]
  smul_free v hv α β h := by
    by_cases hαβ : α = β
    · exact hαβ
    · exfalso
      have hne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
      have hsub : (α - β) • v = 0 := by rw [sub_smul, h, sub_self]
      have hv0 : v = 0 := by
        calc
          v = ((α - β)⁻¹ * (α - β)) • v := by rw [inv_mul_cancel₀ hne, _root_.one_smul]
          _ = (α - β)⁻¹ • ((α - β) • v) := SemigroupAction.mul_smul _ _ _
          _ = 0 := by rw [hsub, _root_.smul_zero]
      exact hv hv0
  closure_quasiKernel := by
    rw [quasiKernel_eq_univ_of_module, AddSubgroup.closure_univ]

/-- Any trivial space (where every vector equals `0`) with any scalar action by a scalar group is
a near-vector space. -/
theorem ofSubsingleton {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    (h0 : ∀ v : V, v = 0) : NearVectorSpace F V where
  one_smul v := (h0 ((1 : F) • v)).trans (h0 v).symm
  mul_smul α β v := (h0 ((α * β) • v)).trans (h0 (α • (β • v))).symm
  smul_add α u v := (h0 (α • (u + v))).trans (h0 (α • u + α • v)).symm
  zero_smul v := h0 ((0 : F) • v)
  signElem_smul v := (h0 ((ScalarGroup.signElem : F) • v)).trans (h0 (-v)).symm
  smul_free _ hv := absurd (h0 _) hv
  closure_quasiKernel := by
    rw [AddSubgroup.eq_top_iff']
    intro v
    apply AddSubgroup.subset_closure
    intro α β
    exact ⟨0, (h0 _).trans (h0 _).symm⟩

/-- Every `Subsingleton` additive group equipped with any scalar action by a scalar group is a
near-vector space. -/
instance instSubsingleton {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [Subsingleton V] : NearVectorSpace F V :=
  ofSubsingleton fun v ↦ Subsingleton.elim v 0

end Constructors

/-! ### 2. Induced addition and André's induced near-field -/

section AddAt

/-- André's induced scalar addition `α +ᵤ β` at a nonzero quasi-kernel vector `u`, guarded to
return `0` outside `quasiKernel F V \ {0}`. -/
noncomputable def addAt (F : Type*) {V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    (u : V) (α β : F) : F := by
  classical
  exact if h : u ∈ quasiKernel F V ∧ u ≠ 0 then
    Classical.choose (mem_quasiKernel_iff.mp h.1 α β)
  else 0

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]

/-- Outside the nonzero quasi-kernel, `addAt F u α β` takes the guarded default `0`. -/
theorem addAt_eq_zero_of_notMem {u : V} (hu : u ∉ quasiKernel F V) (α β : F) :
    addAt F u α β = 0 := by
  unfold addAt
  split_ifs with h
  · exact absurd h.1 hu
  · rfl

/-- At `u = 0`, `addAt F 0 α β` takes the guarded default `0`. -/
@[simp]
theorem addAt_zero_vec (α β : F) : addAt F (0 : V) α β = 0 := by
  unfold addAt
  split_ifs with h
  · exact absurd rfl h.2
  · rfl

/-- Defining property of `addAt`: for `u ∈ quasiKernel F V` with `u ≠ 0`,
`addAt F u α β • u = α • u + β • u`. -/
theorem addAt_spec {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (α β : F) :
    addAt F u α β • u = α • u + β • u := by
  unfold addAt
  split_ifs with h
  · exact (Classical.choose_spec (mem_quasiKernel_iff.mp h.1 α β)).symm
  · exact absurd ⟨hu, hu0⟩ h

variable [NearVectorSpace F V]

/-- Uniqueness characterization of `addAt`: for `u ∈ quasiKernel F V` with `u ≠ 0`,
`addAt F u α β = γ ↔ α • u + β • u = γ • u`. -/
theorem addAt_eq_iff {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) {α β γ : F} :
    addAt F u α β = γ ↔ α • u + β • u = γ • u :=
  ⟨fun h ↦ h ▸ (addAt_spec hu hu0 α β).symm,
    fun h ↦ smul_left_cancel hu0 ((addAt_spec hu hu0 α β).trans h)⟩

/-- Associativity of the induced addition `+ᵤ`. -/
theorem addAt_assoc {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (α β γ : F) :
    addAt F u (addAt F u α β) γ = addAt F u α (addAt F u β γ) := by
  rw [addAt_eq_iff hu hu0, addAt_spec hu hu0, addAt_spec hu hu0, addAt_spec hu hu0, add_assoc]

/-- Commutativity of the induced addition `+ᵤ`. -/
theorem addAt_comm {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (α β : F) :
    addAt F u α β = addAt F u β α := by
  rw [addAt_eq_iff hu hu0, addAt_spec hu hu0, add_comm]

/-- Left additive identity law `0 +ᵤ α = α`. -/
@[simp]
theorem zero_addAt {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (α : F) :
    addAt F u 0 α = α := by
  rw [addAt_eq_iff hu hu0, zero_smul, zero_add]

/-- Right additive identity law `α +ᵤ 0 = α`. -/
@[simp]
theorem addAt_zero {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (α : F) :
    addAt F u α 0 = α := by
  rw [addAt_eq_iff hu hu0, zero_smul, add_zero]

/-- Left additive inverse law `signConj α +ᵤ α = 0`. -/
@[simp]
theorem signConj_addAt_self {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (α : F) :
    addAt F u (ScalarGroup.signConj α) α = 0 := by
  rw [addAt_eq_iff hu hu0, signConj_smul, neg_add_cancel, zero_smul]

/-- Right additive inverse law `α +ᵤ signConj α = 0`. -/
@[simp]
theorem addAt_signConj_self {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (α : F) :
    addAt F u α (ScalarGroup.signConj α) = 0 := by
  rw [addAt_comm hu hu0, signConj_addAt_self hu hu0]

/-- Left distributivity of multiplication over the induced addition `+ᵤ`. -/
theorem mul_addAt {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (lam α β : F) :
    lam * addAt F u α β = addAt F u (lam * α) (lam * β) := by
  symm
  rw [addAt_eq_iff hu hu0]
  calc
    (lam * α) • u + (lam * β) • u = lam • (α • u) + lam • (β • u) := by
      rw [NearVectorSpace.mul_smul, NearVectorSpace.mul_smul]
    _ = lam • (α • u + β • u) := (NearVectorSpace.smul_add lam _ _).symm
    _ = lam • (addAt F u α β • u) := by rw [← addAt_spec hu hu0]
    _ = (lam * addAt F u α β) • u := (NearVectorSpace.mul_smul lam _ u).symm

/-- Scaling formula for the induced addition: for `λ ≠ 0`,
`addAt F (λ • u) α β = addAt F u (α * λ) (β * λ) * λ⁻¹`. -/
theorem addAt_smul {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) (α β : F) :
    addAt F (lam • u) α β = addAt F u (α * lam) (β * lam) * lam⁻¹ := by
  have hlu : lam • u ∈ quasiKernel F V := smul_mem_quasiKernel hu lam
  have hlu0 : lam • u ≠ 0 := smul_ne_zero hlam hu0
  rw [addAt_eq_iff hlu hlu0]
  calc
    α • (lam • u) + β • (lam • u) = (α * lam) • u + (β * lam) • u := by
      rw [← NearVectorSpace.mul_smul, ← NearVectorSpace.mul_smul]
    _ = addAt F u (α * lam) (β * lam) • u := (addAt_spec hu hu0 _ _).symm
    _ = addAt F u (α * lam) (β * lam) • (lam⁻¹ • (lam • u)) := by
      rw [inv_smul_smul hlam u]
    _ = (addAt F u (α * lam) (β * lam) * lam⁻¹) • (lam • u) :=
      (NearVectorSpace.mul_smul _ _ _).symm

end AddAt

/-- The induced left near-field `(F, +ᵤ, 0, signConj, *, 1)` associated with a nonzero
quasi-kernel vector `u ∈ Q(V) \ {0}`. -/
structure InducedNearField (F : Type*) {V : Type*} [Add V] [Zero V] [SMul F V] (u : V)
    (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) : Type _ where
  /-- The underlying scalar in `F`. -/
  val : F

namespace InducedNearField

/-- Two elements of `InducedNearField F u hu hu0` are equal when their underlying scalars agree. -/
@[ext]
theorem ext {F V : Type*} [Add V] [Zero V] [SMul F V] {u : V}
    {hu : u ∈ quasiKernel F V} {hu0 : u ≠ 0}
    {a b : InducedNearField F u hu hu0} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  congr

section BasicEquiv

variable (F : Type*) {V : Type*} [Add V] [Zero V] [SMul F V] (u : V)
  (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)

/-- Canonical bijection between `InducedNearField F u hu hu0` and `F`. -/
def equiv : InducedNearField F u hu hu0 ≃ F where
  toFun := InducedNearField.val
  invFun := InducedNearField.mk
  left_inv _ := rfl
  right_inv _ := rfl

end BasicEquiv

section EquivLemmas

variable {F V : Type*} [Add V] [Zero V] [SMul F V] {u : V}
  {hu : u ∈ quasiKernel F V} {hu0 : u ≠ 0}

/-- Evaluating `InducedNearField.equiv` returns `.val`. -/
@[simp]
theorem equiv_apply (a : InducedNearField F u hu hu0) :
    equiv F u hu hu0 a = a.val := by
  rfl

/-- Applying the inverse of `InducedNearField.equiv` wraps a scalar via `InducedNearField.mk`. -/
@[simp]
theorem equiv_symm_apply (α : F) :
    (equiv F u hu hu0).symm α = ⟨α⟩ := by
  rfl

/-- Coercing `InducedNearField.mk α` via `.val` returns `α`. -/
@[simp]
theorem mk_val (α : F) : (⟨α⟩ : InducedNearField F u hu hu0).val = α := by
  rfl

/-- `.val` is injective on `InducedNearField F u hu hu0`. -/
theorem val_injective : Function.Injective (InducedNearField.val (F := F) (u := u)
    (hu := hu) (hu0 := hu0)) :=
  fun _ _ h ↦ ext h

end EquivLemmas

section Ops

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] {u : V}
  {hu : u ∈ quasiKernel F V} {hu0 : u ≠ 0}

instance instZero : Zero (InducedNearField F u hu hu0) :=
  ⟨⟨0⟩⟩

instance instOne : One (InducedNearField F u hu hu0) :=
  ⟨⟨1⟩⟩

noncomputable instance instAdd : Add (InducedNearField F u hu hu0) :=
  ⟨fun a b ↦ ⟨addAt F u a.val b.val⟩⟩

instance instNeg : Neg (InducedNearField F u hu hu0) :=
  ⟨fun a ↦ ⟨ScalarGroup.signConj a.val⟩⟩

noncomputable instance instSub : Sub (InducedNearField F u hu hu0) :=
  ⟨fun a b ↦ ⟨addAt F u a.val (ScalarGroup.signConj b.val)⟩⟩

instance instMul : Mul (InducedNearField F u hu hu0) :=
  ⟨fun a b ↦ ⟨a.val * b.val⟩⟩

instance instInv : Inv (InducedNearField F u hu hu0) :=
  ⟨fun a ↦ ⟨a.val⁻¹⟩⟩

instance instDiv : Div (InducedNearField F u hu hu0) :=
  ⟨fun a b ↦ ⟨a.val / b.val⟩⟩

instance instPowNat : Pow (InducedNearField F u hu hu0) ℕ :=
  ⟨fun a n ↦ ⟨a.val ^ n⟩⟩

instance instPowInt : Pow (InducedNearField F u hu hu0) ℤ :=
  ⟨fun a k ↦ ⟨a.val ^ k⟩⟩

/-- The underlying scalar of `0` in `InducedNearField F u hu hu0` is `0 : F`. -/
@[simp]
theorem zero_val : (0 : InducedNearField F u hu hu0).val = 0 := by
  rfl

/-- The underlying scalar of `1` in `InducedNearField F u hu hu0` is `1 : F`. -/
@[simp]
theorem one_val : (1 : InducedNearField F u hu hu0).val = 1 := by
  rfl

/-- The underlying scalar of `a + b` in `InducedNearField F u hu hu0` is `addAt F u a.val b.val`. -/
@[simp]
theorem add_val (a b : InducedNearField F u hu hu0) : (a + b).val = addAt F u a.val b.val := by
  rfl

/-- The underlying scalar of `-a` in `InducedNearField F u hu hu0` is
`ScalarGroup.signConj a.val`. -/
@[simp]
theorem neg_val (a : InducedNearField F u hu hu0) : (-a).val = ScalarGroup.signConj a.val := by
  rfl

/-- The underlying scalar of `a - b` in `InducedNearField F u hu hu0` is
`addAt F u a.val (ScalarGroup.signConj b.val)`. -/
@[simp]
theorem sub_val (a b : InducedNearField F u hu hu0) :
    (a - b).val = addAt F u a.val (ScalarGroup.signConj b.val) := by
  rfl

/-- The underlying scalar of `a * b` in `InducedNearField F u hu hu0` is `a.val * b.val`. -/
@[simp]
theorem mul_val (a b : InducedNearField F u hu hu0) : (a * b).val = a.val * b.val := by
  rfl

/-- The underlying scalar of `a⁻¹` in `InducedNearField F u hu hu0` is `a.val⁻¹`. -/
@[simp]
theorem inv_val (a : InducedNearField F u hu hu0) : (a⁻¹).val = a.val⁻¹ := by
  rfl

/-- The underlying scalar of `a / b` in `InducedNearField F u hu hu0` is `a.val / b.val`. -/
@[simp]
theorem div_val (a b : InducedNearField F u hu hu0) : (a / b).val = a.val / b.val := by
  rfl

/-- The underlying scalar of `a ^ n` in `InducedNearField F u hu hu0` is `a.val ^ n`. -/
@[simp]
theorem pow_val (a : InducedNearField F u hu hu0) (n : ℕ) : (a ^ n).val = a.val ^ n := by
  rfl

/-- The underlying scalar of `a ^ k` in `InducedNearField F u hu hu0` is `a.val ^ k`. -/
@[simp]
theorem zpow_val (a : InducedNearField F u hu hu0) (k : ℤ) : (a ^ k).val = a.val ^ k := by
  rfl

variable (F u hu hu0) in
/-- Multiplicative equivalence `InducedNearField F u hu hu0 ≃* F` preserving multiplication. -/
def mulEquiv : InducedNearField F u hu hu0 ≃* F where
  toEquiv := equiv F u hu hu0
  map_mul' _ _ := rfl

/-- Evaluating `InducedNearField.mulEquiv` returns `.val`. -/
@[simp]
theorem mulEquiv_apply (a : InducedNearField F u hu hu0) :
    mulEquiv F u hu hu0 a = a.val := by
  rfl

/-- Applying the inverse of `InducedNearField.mulEquiv` wraps a scalar via
`InducedNearField.mk`. -/
@[simp]
theorem mulEquiv_symm_apply (α : F) :
    (mulEquiv F u hu hu0).symm α = ⟨α⟩ := by
  rfl

/-- The multiplicative structure of `InducedNearField F u hu hu0` forms a `GroupWithZero`. -/
instance instGroupWithZero : GroupWithZero (InducedNearField F u hu hu0) where
  mul := (· * ·)
  mul_assoc a b c := ext (mul_assoc a.val b.val c.val)
  one := 1
  one_mul a := ext (one_mul a.val)
  mul_one a := ext (mul_one a.val)
  npow n a := a ^ n
  npow_zero a := ext (pow_zero a.val)
  npow_succ n a := ext (pow_succ a.val n)
  zero := 0
  zero_mul a := ext (zero_mul a.val)
  mul_zero a := ext (mul_zero a.val)
  inv := (·⁻¹)
  div := (· / ·)
  div_eq_mul_inv a b := ext (div_eq_mul_inv a.val b.val)
  zpow k a := a ^ k
  zpow_zero' a := ext (zpow_zero a.val)
  zpow_succ' n a := ext (DivInvMonoid.zpow_succ' n a.val)
  zpow_neg' n a := ext (DivInvMonoid.zpow_neg' n a.val)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg InducedNearField.val h)⟩
  inv_zero := ext inv_zero
  mul_inv_cancel a ha := ext (mul_inv_cancel₀ (a := a.val) fun h ↦ ha (ext h))

end Ops

section NearFieldStructure

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]
  {u : V} {hu : u ∈ quasiKernel F V} {hu0 : u ≠ 0}

/-- On `InducedNearField F u hu hu0`, the induced addition `addAt F u` forms an `AddCommGroup`. -/
noncomputable instance instAddCommGroup : AddCommGroup (InducedNearField F u hu hu0) where
  add := (· + ·)
  add_assoc a b c := ext (addAt_assoc hu hu0 a.val b.val c.val)
  zero := 0
  zero_add a := ext (zero_addAt hu hu0 a.val)
  add_zero a := ext (addAt_zero hu hu0 a.val)
  nsmul := nsmulRec
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel a := ext (signConj_addAt_self hu hu0 a.val)
  add_comm a b := ext (addAt_comm hu hu0 a.val b.val)

/-- André's Induced Near-Field Theorem: `InducedNearField F u hu hu0` is canonically a
`LeftNearField`. -/
noncomputable instance instLeftNearField : LeftNearField (InducedNearField F u hu hu0) where
  toAddCommGroup := instAddCommGroup
  mul := (· * ·)
  mul_assoc a b c := ext (mul_assoc a.val b.val c.val)
  one := 1
  one_mul a := ext (one_mul a.val)
  mul_one a := ext (mul_one a.val)
  npow n a := a ^ n
  npow_zero a := ext (pow_zero a.val)
  npow_succ n a := ext (pow_succ a.val n)
  zero_mul a := ext (zero_mul a.val)
  mul_zero a := ext (mul_zero a.val)
  inv := (·⁻¹)
  div := (· / ·)
  div_eq_mul_inv a b := ext (div_eq_mul_inv a.val b.val)
  zpow k a := a ^ k
  zpow_zero' a := ext (zpow_zero a.val)
  zpow_succ' n a := ext (DivInvMonoid.zpow_succ' n a.val)
  zpow_neg' n a := ext (DivInvMonoid.zpow_neg' n a.val)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg InducedNearField.val h)⟩
  inv_zero := ext inv_zero
  mul_inv_cancel a ha := ext (mul_inv_cancel₀ (a := a.val) fun h ↦ ha (ext h))
  left_distrib a b c := ext (mul_addAt hu hu0 a.val b.val c.val)

/-- The scalar group sign element of `InducedNearField F u hu hu0` has underlying scalar
`ScalarGroup.signElem : F`. -/
theorem signElem_val :
    (ScalarGroup.signElem : InducedNearField F u hu hu0).val = ScalarGroup.signElem := by
  rw [LeftNearField.signElem_eq_neg_one, neg_val, one_val, ScalarGroup.signConj_one]

omit [NearVectorSpace F V] in
/-- Induced addition in `InducedNearField` respects scalar action on `u`. -/
theorem add_smul (a b : InducedNearField F u hu hu0) :
    (a + b).val • u = a.val • u + b.val • u := by
  rw [add_val, addAt_spec hu hu0]

/-- Negation in `InducedNearField` corresponds to additive negation of the action on `u`. -/
theorem neg_smul (a : InducedNearField F u hu hu0) :
    (-a).val • u = -(a.val • u) := by
  rw [neg_val, signConj_smul]

end NearFieldStructure

end InducedNearField

end NearVectorSpace

/-! ### 3. Near-subspaces and André's Subspace Theorem -/

/-- A near-subspace of `V` over `F` is an additive subgroup of `V` that is invariant under scalar
multiplication by `F`. -/
structure NearSubspace (F : Type*) (V : Type*) [AddCommGroup V] [SMul F V] : Type _
    extends AddSubgroup V, SubMulAction F V

/-- Reinterpret a `NearSubspace` as an `AddSubgroup`. -/
add_decl_doc NearSubspace.toAddSubgroup

/-- Reinterpret a `NearSubspace` as a `SubMulAction`. -/
add_decl_doc NearSubspace.toSubMulAction

namespace NearSubspace

open NearVectorSpace

section SetLikeAPI

variable {F V : Type*} [AddCommGroup V] [SMul F V]

instance instSetLike : SetLike (NearSubspace F V) V where
  coe W := W.carrier
  coe_injective W₁ W₂ h := by
    cases W₁
    cases W₂
    congr
    exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (NearSubspace F V) :=
  .ofSetLike (NearSubspace F V)

initialize_simps_projections NearSubspace (carrier → coe, as_prefix coe)

@[simp]
theorem carrier_eq_coe (W : NearSubspace F V) : W.carrier = W := by
  rfl

instance instAddSubgroupClass : AddSubgroupClass (NearSubspace F V) V where
  zero_mem W := W.toAddSubgroup.zero_mem'
  add_mem {W} := W.toAddSubgroup.add_mem'
  neg_mem {W} := W.toAddSubgroup.neg_mem'

instance instSMulMemClass : SMulMemClass (NearSubspace F V) F V where
  smul_mem {W} α _ hx := W.smul_mem' α hx

/-- Two near-subspaces are equal if and only if they have the same elements. -/
@[ext]
theorem ext {W₁ W₂ : NearSubspace F V} (h : ∀ x : V, x ∈ W₁ ↔ x ∈ W₂) : W₁ = W₂ :=
  SetLike.ext h

/-- Coercion from a near-subspace `W` to `AddSubgroup V` is injective. -/
theorem toAddSubgroup_injective :
    Function.Injective (toAddSubgroup : NearSubspace F V → AddSubgroup V) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : AddSubgroup V → Set V) h)

/-- Two near-subspaces are equal if and only if their underlying additive subgroups agree. -/
@[simp]
theorem toAddSubgroup_inj {W₁ W₂ : NearSubspace F V} :
    W₁.toAddSubgroup = W₂.toAddSubgroup ↔ W₁ = W₂ :=
  toAddSubgroup_injective.eq_iff

/-- The underlying set of `W.toAddSubgroup` equals `(W : Set V)`. -/
@[simp]
theorem coe_toAddSubgroup (W : NearSubspace F V) : (W.toAddSubgroup : Set V) = W := by
  rfl

/-- Membership in `W.toAddSubgroup` is equivalent to membership in `W`. -/
@[simp]
theorem mem_toAddSubgroup (W : NearSubspace F V) (x : V) : x ∈ W.toAddSubgroup ↔ x ∈ W :=
  Iff.rfl

/-- Coercion from a near-subspace `W` to `SubMulAction F V` is injective. -/
theorem toSubMulAction_injective :
    Function.Injective (toSubMulAction : NearSubspace F V → SubMulAction F V) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : SubMulAction F V → Set V) h)

/-- Two near-subspaces are equal if and only if their underlying `SubMulAction`s agree. -/
theorem toSubMulAction_inj {W₁ W₂ : NearSubspace F V} :
    W₁.toSubMulAction = W₂.toSubMulAction ↔ W₁ = W₂ :=
  toSubMulAction_injective.eq_iff

/-- The underlying set of `W.toSubMulAction` equals `(W : Set V)`. -/
@[simp]
theorem coe_toSubMulAction (W : NearSubspace F V) : (W.toSubMulAction : Set V) = W := by
  rfl

/-- Scalar multiplication in a near-subspace `W` coerces directly to scalar multiplication in
`V`. -/
@[simp, norm_cast]
theorem coe_smul (W : NearSubspace F V) (α : F) (w : W) : ((α • w : W) : V) = α • (w : V) := by
  rfl

/-- A near-subspace contains `0`. -/
protected theorem zero_mem (W : NearSubspace F V) : (0 : V) ∈ W :=
  zero_mem W

/-- A near-subspace is closed under addition. -/
protected theorem add_mem {W : NearSubspace F V} {x y : V} (hx : x ∈ W) (hy : y ∈ W) :
    x + y ∈ W :=
  add_mem hx hy

/-- A near-subspace is closed under negation. -/
protected theorem neg_mem {W : NearSubspace F V} {x : V} (hx : x ∈ W) : -x ∈ W :=
  neg_mem hx

/-- A near-subspace is closed under subtraction. -/
protected theorem sub_mem {W : NearSubspace F V} {x y : V} (hx : x ∈ W) (hy : y ∈ W) :
    x - y ∈ W :=
  sub_mem hx hy

/-- A near-subspace is closed under scalar multiplication. -/
protected theorem smul_mem (W : NearSubspace F V) (α : F) {x : V} (hx : x ∈ W) : α • x ∈ W :=
  SMulMemClass.smul_mem α hx

end SetLikeAPI

section LatticeAndSpan

variable {F V : Type*} [AddCommGroup V] [SMul F V]

instance instTop : Top (NearSubspace F V) :=
  ⟨{ (⊤ : AddSubgroup V) with
      carrier := Set.univ
      smul_mem' := fun _ _ _ ↦ trivial }⟩

/-- The top near-subspace equals `Set.univ` as a set. -/
@[simp]
theorem top_coe : ((⊤ : NearSubspace F V) : Set V) = Set.univ := by
  rfl

/-- Every vector belongs to `⊤ : NearSubspace F V`. -/
@[simp]
theorem mem_top (x : V) : x ∈ (⊤ : NearSubspace F V) :=
  trivial

/-- The underlying additive subgroup of `⊤` is `⊤`. -/
@[simp]
theorem top_toAddSubgroup : (⊤ : NearSubspace F V).toAddSubgroup = ⊤ := by
  rfl

instance instInfSet : InfSet (NearSubspace F V) :=
  ⟨fun S ↦
    { carrier := ⋂ W ∈ S, (W : Set V)
      zero_mem' := by simp [zero_mem]
      add_mem' := by simp +contextual [add_mem]
      neg_mem' := by simp +contextual
      smul_mem' := by simp +contextual [SMulMemClass.smul_mem] }⟩

instance instMin : Min (NearSubspace F V) :=
  ⟨fun W₁ W₂ ↦
    { carrier := (W₁ : Set V) ∩ W₂
      zero_mem' := by simp [zero_mem]
      add_mem' := fun ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ ↦ ⟨add_mem hx₁ hy₁, add_mem hx₂ hy₂⟩
      neg_mem' := fun ⟨hx₁, hx₂⟩ ↦ ⟨neg_mem hx₁, neg_mem hx₂⟩
      smul_mem' := fun α _ ⟨hx₁, hx₂⟩ ↦
        ⟨SMulMemClass.smul_mem α hx₁, SMulMemClass.smul_mem α hx₂⟩ }⟩

/-- The intersection `W₁ ⊓ W₂` has underlying set `W₁ ∩ W₂`. -/
@[simp]
theorem coe_inf (W₁ W₂ : NearSubspace F V) :
    ((W₁ ⊓ W₂ : NearSubspace F V) : Set V) = (W₁ : Set V) ∩ W₂ := by
  rfl

/-- Membership in `W₁ ⊓ W₂` is equivalent to membership in both `W₁` and `W₂`. -/
@[simp]
theorem mem_inf {W₁ W₂ : NearSubspace F V} {x : V} : x ∈ W₁ ⊓ W₂ ↔ x ∈ W₁ ∧ x ∈ W₂ :=
  Iff.rfl

/-- The infimum `sInf S` has underlying set `⋂ W ∈ S, (W : Set V)`. -/
@[simp, norm_cast]
theorem coe_sInf (S : Set (NearSubspace F V)) :
    ((sInf S : NearSubspace F V) : Set V) = ⋂ W ∈ S, (W : Set V) := by
  rfl

/-- Membership in `sInf S` is equivalent to membership in every `W ∈ S`. -/
@[simp]
theorem mem_sInf {S : Set (NearSubspace F V)} {x : V} : x ∈ sInf S ↔ ∀ W ∈ S, x ∈ W :=
  Set.mem_iInter₂

/-- The indexed infimum `⨅ i, W i` has underlying set `⋂ i, (W i : Set V)`. -/
@[simp, norm_cast]
theorem coe_iInf {ι : Sort*} (W : ι → NearSubspace F V) :
    ((⨅ i, W i : NearSubspace F V) : Set V) = ⋂ i, (W i : Set V) := by
  rw [iInf, coe_sInf]
  simp only [Set.mem_range, Set.iInter_exists, Set.iInter_iInter_eq']

/-- Membership in `⨅ i, W i` is equivalent to membership in every `W i`. -/
@[simp]
theorem mem_iInf {ι : Sort*} (W : ι → NearSubspace F V) {x : V} :
    x ∈ ⨅ i, W i ↔ ∀ i, x ∈ W i := by
  rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]
  rfl

variable (F) in
/-- The near-subspace generated by a subset `s : Set V`. -/
def span (s : Set V) : NearSubspace F V :=
  sInf {W : NearSubspace F V | s ⊆ W}

variable (F) in
/-- Definitional expansion of `NearSubspace.span`. -/
theorem span_def (s : Set V) : span F s = sInf {W : NearSubspace F V | s ⊆ W} := by
  rfl

/-- Membership in `NearSubspace.span F s`: `x ∈ span F s` if and only if `x ∈ W` for every
near-subspace `W` containing `s`. -/
theorem mem_span_iff {s : Set V} {x : V} :
    x ∈ span F s ↔ ∀ W : NearSubspace F V, s ⊆ W → x ∈ W := by
  simp [span_def]

/-- Every set `s` is contained in `NearSubspace.span F s`. -/
theorem subset_span {s : Set V} : s ⊆ span F s :=
  fun _ hx ↦ mem_span_iff.mpr fun _ hW ↦ hW hx

/-- `span F s ≤ W` if and only if `s ⊆ W`. -/
theorem span_le {s : Set V} {W : NearSubspace F V} : span F s ≤ W ↔ s ⊆ W :=
  ⟨fun h ↦ Set.Subset.trans subset_span h, fun h _ hx ↦ mem_span_iff.mp hx W h⟩

/-- `NearSubspace.span` is monotone in its generating set. -/
@[gcongr, mono]
theorem span_mono {s t : Set V} (h : s ⊆ t) : span F s ≤ span F t :=
  span_le.mpr (Set.Subset.trans h subset_span)

/-- The near-subspace span of a near-subspace equals itself. -/
@[simp]
theorem span_eq (W : NearSubspace F V) : span F (W : Set V) = W :=
  le_antisymm (span_le.mpr Set.Subset.rfl) subset_span

end LatticeAndSpan

section CompleteLatticeSection

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

instance instBot : Bot (NearSubspace F V) :=
  ⟨{ (⊥ : AddSubgroup V) with
      carrier := {0}
      smul_mem' := fun α x hx ↦ by
        simp only [Set.mem_singleton_iff] at hx ⊢
        rw [hx, NearVectorSpace.smul_zero] }⟩

instance instInhabited : Inhabited (NearSubspace F V) :=
  ⟨⊥⟩

/-- The bottom near-subspace has underlying set `{0}`. -/
@[simp]
theorem bot_coe : ((⊥ : NearSubspace F V) : Set V) = {0} := by
  rfl

/-- Only `0` belongs to `⊥ : NearSubspace F V`. -/
@[simp]
theorem mem_bot {x : V} : x ∈ (⊥ : NearSubspace F V) ↔ x = 0 :=
  Set.mem_singleton_iff

/-- The underlying additive subgroup of `⊥` is `⊥`. -/
@[simp]
theorem bot_toAddSubgroup : (⊥ : NearSubspace F V).toAddSubgroup = ⊥ := by
  rfl

/-- The near-subspaces of a near-vector space form a complete lattice. -/
noncomputable instance instCompleteLattice : CompleteLattice (NearSubspace F V) where
  bot := ⊥
  bot_le W x hx := by
    have hx0 : x = 0 := mem_bot.mp hx
    rw [hx0]
    exact zero_mem W
  top := ⊤
  le_top _ _ _ := trivial
  sup W₁ W₂ := sInf {W | W₁ ≤ W ∧ W₂ ≤ W}
  le_sup_left _ _ := Set.subset_iInter₂ fun _ ⟨h, _⟩ ↦ h
  le_sup_right _ _ := Set.subset_iInter₂ fun _ ⟨_, h⟩ ↦ h
  sup_le _ _ _ h₁ h₂ := Set.biInter_subset_of_mem ⟨h₁, h₂⟩
  inf := (· ⊓ ·)
  le_inf _ _ _ := Set.subset_inter
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  sSup S := sInf {W | ∀ W' ∈ S, W' ≤ W}
  isLUB_sSup S :=
    ⟨fun W' hW' _ hx ↦ mem_sInf.mpr fun U hU ↦ hU W' hW' hx,
      fun U hU _ hx ↦ mem_sInf.mp hx U hU⟩
  isGLB_sInf S :=
    ⟨fun W' hW' _ hx ↦ mem_sInf.mp hx W' hW',
      fun U hU _ hx ↦ mem_sInf.mpr fun W' hW' ↦ hU hW' hx⟩

variable (F V) in
/-- `NearSubspace.span F` forms a Galois insertion with the coercion to `Set V`. -/
protected def gi : GaloisInsertion (span F (V := V)) SetLike.coe where
  choice s _ := span F s
  gc _ _ := span_le
  le_l_u _ := subset_span
  choice_eq _ _ := rfl

/-- The near-subspace span of the empty set is `⊥`. -/
@[simp]
theorem span_empty : span F (∅ : Set V) = ⊥ :=
  (NearSubspace.gi F V).gc.l_bot

/-- Explicit characterization of the underlying additive subgroup of `NearSubspace.span F s`:
it is the additive subgroup generated by `{α • v | α : F, v ∈ s}`. -/
theorem toAddSubgroup_span (s : Set V) :
    (span F s).toAddSubgroup = AddSubgroup.closure {y : V | ∃ α : F, ∃ v ∈ s, α • v = y} := by
  let H : AddSubgroup V := AddSubgroup.closure {y : V | ∃ α : F, ∃ v ∈ s, α • v = y}
  have hsmul : ∀ (lam : F) {x : V}, x ∈ H → lam • x ∈ H := by
    intro lam x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨α, v, hv, rfl⟩ := hy
      exact AddSubgroup.subset_closure ⟨lam * α, v, hv, NearVectorSpace.mul_smul lam α v⟩
    | zero =>
      rw [NearVectorSpace.smul_zero]
      exact H.zero_mem
    | add a b _ _ iha ihb =>
      rw [NearVectorSpace.smul_add]
      exact H.add_mem iha ihb
    | neg a _ iha =>
      rw [NearVectorSpace.smul_neg]
      exact H.neg_mem iha
  let W : NearSubspace F V := { H with smul_mem' := hsmul }
  have hsW : s ⊆ W := fun v hv ↦
    AddSubgroup.subset_closure ⟨1, v, hv, NearVectorSpace.one_smul v⟩
  apply le_antisymm
  · exact span_le.mpr hsW
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨α, v, hv, rfl⟩
    exact (span F s).smul_mem α (subset_span hv)

end CompleteLatticeSection

section AndresSubspaceTheorem

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

private theorem exists_zipWith_smul_sub_eq
    (α β γ₁ : F) (t : List V) (ht : ∀ u ∈ t, u ∈ quasiKernel F V) :
    ∃ cs : List F, cs.length = t.length ∧
      (List.zipWith (· • ·) cs t).sum = α • t.sum + β • t.sum - γ₁ • t.sum := by
  induction t with
  | nil => exact ⟨[], rfl, by simp [NearVectorSpace.smul_zero]⟩
  | cons u t ih =>
    have hu : u ∈ quasiKernel F V := ht u List.mem_cons_self
    obtain ⟨cs', hlen, hsum⟩ := ih fun x hx ↦ ht x (List.mem_cons_of_mem u hx)
    obtain ⟨γ, hγ⟩ := (mem_quasiKernel_iff.mp hu) α β
    obtain ⟨δ, hδ⟩ := (mem_quasiKernel_iff.mp hu) γ (ScalarGroup.signConj γ₁)
    refine ⟨δ :: cs', by simp [hlen], ?_⟩
    simp only [List.zipWith_cons_cons, List.sum_cons, hsum]
    have huδ : δ • u = α • u + β • u - γ₁ • u := by
      rw [← hδ, hγ, signConj_smul, ← sub_eq_add_neg]
    rw [huδ, NearVectorSpace.smul_add, NearVectorSpace.smul_add, NearVectorSpace.smul_add]
    abel

private theorem exists_split_of_zipWith_smul_sum_ne_zero :
    ∀ {cs : List F} {t : List V}, cs.length = t.length →
      (List.zipWith (· • ·) cs t).sum ≠ 0 →
      ∃ (cs₁ cs₂ : List F) (c : F) (t₁ t₂ : List V) (u : V),
        cs = cs₁ ++ c :: cs₂ ∧ t = t₁ ++ u :: t₂ ∧ cs₁.length = t₁.length ∧ c ≠ 0
  | [], [], _, h => absurd (by simp) h
  | c :: cs, u :: t, hlen, hsum => by
    by_cases hc : c = 0
    · subst hc
      have hsum' : (List.zipWith (· • ·) cs t).sum ≠ 0 := by
        rw [List.zipWith_cons_cons, List.sum_cons, NearVectorSpace.zero_smul, zero_add] at hsum
        exact hsum
      obtain ⟨cs₁, cs₂, d, t₁, t₂, v, rfl, rfl, hlen', hd⟩ :=
        exists_split_of_zipWith_smul_sum_ne_zero (by simpa using hlen) hsum'
      exact ⟨0 :: cs₁, cs₂, d, u :: t₁, t₂, v, rfl, rfl, by simp [hlen'], hd⟩
    · exact ⟨[], cs, c, [], t, u, rfl, rfl, rfl, hc⟩

private theorem sum_zipWith_map_mul (lam : F) :
    ∀ (cs : List F) (t : List V),
      (List.zipWith (· • ·) (cs.map (lam * ·)) t).sum = lam • (List.zipWith (· • ·) cs t).sum
  | [], _ => by simp [NearVectorSpace.smul_zero]
  | _, [] => by simp [NearVectorSpace.smul_zero]
  | c :: cs, u :: t => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons,
      NearVectorSpace.mul_smul, NearVectorSpace.smul_add]
    rw [sum_zipWith_map_mul lam cs t]

private theorem zipWith_mem_quasiKernel {t : List V}
    (ht : ∀ u ∈ t, u ∈ quasiKernel F V) :
    ∀ (cs : List F) (x : V), x ∈ List.zipWith (· • ·) cs t → x ∈ quasiKernel F V := by
  induction t with
  | nil => intro cs x hx; simp at hx
  | cons u t ih =>
    intro cs x hx
    cases cs with
    | nil => simp at hx
    | cons c cs =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact smul_mem_quasiKernel (ht u List.mem_cons_self) c
      · exact ih (fun y hy ↦ ht y (List.mem_cons_of_mem u hy)) cs x hx

private theorem exists_list_sum_sub_zipWith_quasiKernel :
    ∀ (cs : List F) (t : List V), cs.length = t.length → (∀ u ∈ t, u ∈ quasiKernel F V) →
      ∃ l : List V, l.length = t.length ∧ (∀ v ∈ l, v ∈ quasiKernel F V) ∧
        l.sum = t.sum - (List.zipWith (· • ·) cs t).sum
  | [], [], _, _ => ⟨[], rfl, ⟨fun _ h ↦ False.elim (List.not_mem_nil h), (sub_self (0 : V)).symm⟩⟩
  | c :: cs, u :: t, hlen, ht => by
    have hu : u ∈ quasiKernel F V := ht u List.mem_cons_self
    obtain ⟨l', hlen', hl', hsum'⟩ :=
      exists_list_sum_sub_zipWith_quasiKernel cs t (by simpa using hlen)
        fun y hy ↦ ht y (List.mem_cons_of_mem u hy)
    obtain ⟨δ, hδ⟩ := (mem_quasiKernel_iff.mp hu) (1 : F) (ScalarGroup.signConj c)
    refine ⟨δ • u :: l', by simp [hlen'], fun v hv ↦ ?_, ?_⟩
    · simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact smul_mem_quasiKernel hu δ
      · exact hl' v hv
    · have huc : δ • u = u - c • u := by
        rw [← hδ, NearVectorSpace.one_smul, signConj_smul, ← sub_eq_add_neg]
      simp only [List.sum_cons, List.zipWith_cons_cons, hsum', huc]
      abel

omit [ScalarGroup F] [AddCommGroup V] [NearVectorSpace F V] in
private theorem zipWith_append_of_length_eq :
    ∀ (cs₁ cs₂ : List F) (t₁ t₂ : List V), cs₁.length = t₁.length →
      List.zipWith (· • ·) (cs₁ ++ cs₂) (t₁ ++ t₂) =
        List.zipWith (· • ·) cs₁ t₁ ++ List.zipWith (· • ·) cs₂ t₂
  | [], cs₂, [], t₂, _ => rfl
  | c :: cs₁, cs₂, u :: t₁, t₂, hlen => by
    simp only [List.cons_append, List.zipWith_cons_cons]
    congr 1
    exact zipWith_append_of_length_eq cs₁ cs₂ t₁ t₂ (by simpa using hlen)

/-- **André's Subspace Theorem**: every near-subspace `W` of a near-vector space `V` is generated as
an additive subgroup by `W ∩ quasiKernel F V`. -/
theorem closure_inter_quasiKernel (W : NearSubspace F V) :
    AddSubgroup.closure ((W : Set V) ∩ quasiKernel F V) = W.toAddSubgroup := by
  apply le_antisymm
  · exact (AddSubgroup.closure_le _).mpr Set.inter_subset_left
  · have hstrong : ∀ (n : ℕ) (w : V) (l : List V),
        w ∈ W → l.length ≤ n → (∀ u ∈ l, u ∈ quasiKernel F V) → l.sum = w →
        w ∈ AddSubgroup.closure ((W : Set V) ∩ quasiKernel F V) := by
      intro n
      induction n with
      | zero =>
        intro w l _ hlen _ hsum
        have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hl
        rw [← hsum]
        exact zero_mem _
      | succ n ih =>
        intro w l hwW hlen hlQ hsum
        rcases Nat.lt_or_eq_of_le hlen with hlt | heq
        · exact ih w l hwW (Nat.lt_succ_iff.mp hlt) hlQ hsum
        · by_cases hwQ : w ∈ quasiKernel F V
          · exact AddSubgroup.subset_closure ⟨hwW, hwQ⟩
          · cases l with
            | nil => simp at heq
            | cons u₁ t =>
              have htlen : t.length = n := by simpa using heq
              have hu₁Q : u₁ ∈ quasiKernel F V := hlQ u₁ List.mem_cons_self
              have htQ : ∀ u ∈ t, u ∈ quasiKernel F V :=
                fun u hu ↦ hlQ u (List.mem_cons_of_mem u₁ hu)
              have hwQ' : ¬ ∀ α β : F, ∃ γ : F, α • w + β • w = γ • w := by
                simpa [mem_quasiKernel_iff] using hwQ
              push Not at hwQ'
              obtain ⟨α, β, hαβ⟩ := hwQ'
              obtain ⟨γ₁, hγ₁⟩ := (mem_quasiKernel_iff.mp hu₁Q) α β
              let w' : V := α • w + β • w - γ₁ • w
              have hw'W : w' ∈ W :=
                W.sub_mem (W.add_mem (W.smul_mem α hwW) (W.smul_mem β hwW)) (W.smul_mem γ₁ hwW)
              have hw'ne : w' ≠ 0 := sub_ne_zero.mpr (hαβ γ₁)
              obtain ⟨cs, hcslen, hcs_sum⟩ := exists_zipWith_smul_sub_eq α β γ₁ t htQ
              have hw'_eq : w' = (List.zipWith (· • ·) cs t).sum := by
                have hw_eq : w = u₁ + t.sum := by simpa [List.sum_cons] using hsum.symm
                calc
                  w' = α • (u₁ + t.sum) + β • (u₁ + t.sum) - γ₁ • (u₁ + t.sum) := by
                    dsimp [w']; rw [hw_eq]
                  _ = (α • u₁ + β • u₁ - γ₁ • u₁) +
                      (α • t.sum + β • t.sum - γ₁ • t.sum) := by
                    rw [NearVectorSpace.smul_add, NearVectorSpace.smul_add,
                      NearVectorSpace.smul_add]
                    abel
                  _ = (List.zipWith (· • ·) cs t).sum := by
                    rw [hγ₁, sub_self, zero_add, hcs_sum]
              have hcs_ne : (List.zipWith (· • ·) cs t).sum ≠ 0 := hw'_eq ▸ hw'ne
              obtain ⟨cs₁, cs₂, c, t₁, t₂, u, hcs_eq, ht_eq, hlen₁, hc⟩ :=
                exists_split_of_zipWith_smul_sum_ne_zero hcslen hcs_ne
              have hlen₂ : cs₂.length = t₂.length := by
                have := hcslen
                rw [hcs_eq, ht_eq] at this
                simp only [List.length_append, List.length_cons] at this
                omega
              let w₁ : V := c⁻¹ • w'
              have hw₁W : w₁ ∈ W := W.smul_mem c⁻¹ hw'W
              have hw₁_eq : w₁ = (List.zipWith (· • ·) (cs.map (c⁻¹ * ·)) t).sum := by
                rw [sum_zipWith_map_mul, ← hw'_eq]
              have hw₁_len : (List.zipWith (· • ·) (cs.map (c⁻¹ * ·)) t).length ≤ n := by
                rw [List.length_zipWith, List.length_map, hcslen, min_self, htlen]
              have hw₁_mem : w₁ ∈ AddSubgroup.closure ((W : Set V) ∩ quasiKernel F V) :=
                ih w₁ _ hw₁W hw₁_len (zipWith_mem_quasiKernel htQ _) hw₁_eq.symm
              let ds₁ : List F := cs₁.map (c⁻¹ * ·)
              let ds₂ : List F := cs₂.map (c⁻¹ * ·)
              have ht₁Q : ∀ x ∈ t₁, x ∈ quasiKernel F V := fun x hx ↦
                htQ x (by rw [ht_eq]; exact List.mem_append_left _ hx)
              have ht₂Q : ∀ x ∈ t₂, x ∈ quasiKernel F V := fun x hx ↦
                htQ x (by rw [ht_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem u hx))
              have hds₁len : ds₁.length = t₁.length := by
                rw [List.length_map, hlen₁]
              have hds₂len : ds₂.length = t₂.length := by
                rw [List.length_map, hlen₂]
              obtain ⟨l₁, hl₁len, hl₁Q, hl₁sum⟩ :=
                exists_list_sum_sub_zipWith_quasiKernel ds₁ t₁ hds₁len ht₁Q
              obtain ⟨l₂, hl₂len, hl₂Q, hl₂sum⟩ :=
                exists_list_sum_sub_zipWith_quasiKernel ds₂ t₂ hds₂len ht₂Q
              have hw₂_eq : w - w₁ = (u₁ :: (l₁ ++ l₂)).sum := by
                have hsplit_sum : w₁ =
                    (List.zipWith (· • ·) ds₁ t₁).sum + u +
                    (List.zipWith (· • ·) ds₂ t₂).sum := by
                  rw [hw₁_eq, hcs_eq, ht_eq]
                  simp only [ds₁, ds₂, List.map_append, List.map_cons]
                  rw [zipWith_append_of_length_eq _ _ _ _ (by rw [List.length_map, hlen₁])]
                  rw [List.zipWith_cons_cons, List.sum_append, List.sum_cons,
                    inv_mul_cancel₀ hc, NearVectorSpace.one_smul]
                  abel
                have hw_split : w = u₁ + t₁.sum + u + t₂.sum := by
                  have := hsum.symm
                  rw [List.sum_cons, ht_eq, List.sum_append, List.sum_cons] at this
                  simpa [add_assoc] using this
                rw [List.sum_cons, List.sum_append, hl₁sum, hl₂sum, hw_split, hsplit_sum]
                abel
              have hw₂_len : (u₁ :: (l₁ ++ l₂)).length ≤ n := by
                have hlen_t : t₁.length + (t₂.length + 1) = n := by
                  have := htlen
                  rw [ht_eq, List.length_append, List.length_cons] at this
                  exact this
                simp only [List.length_cons, List.length_append, hl₁len, hl₂len]
                omega
              have hw₂Q : ∀ x ∈ u₁ :: (l₁ ++ l₂), x ∈ quasiKernel F V := by
                intro x hx
                simp only [List.mem_cons, List.mem_append] at hx
                rcases hx with rfl | hx | hx
                · exact hu₁Q
                · exact hl₁Q x hx
                · exact hl₂Q x hx
              have hw₂_mem : w - w₁ ∈ AddSubgroup.closure ((W : Set V) ∩ quasiKernel F V) :=
                ih (w - w₁) (u₁ :: (l₁ ++ l₂)) (W.sub_mem hwW hw₁W) hw₂_len hw₂Q hw₂_eq.symm
              simpa [sub_add_cancel] using add_mem hw₂_mem hw₁_mem
    intro w hwW
    obtain ⟨l, hlQ, hsum⟩ := exists_list_sum_quasiKernel (F := F) w
    exact hstrong l.length w l hwW le_rfl hlQ hsum

omit [ScalarGroup F] [NearVectorSpace F V] in
/-- Elementwise characterization of the quasi-kernel of a near-subspace: `w : W` lies in
`quasiKernel F W` if and only if `(w : V)` lies in `quasiKernel F V`. -/
theorem mem_quasiKernel_coe_iff (W : NearSubspace F V) {w : W} :
    w ∈ quasiKernel F W ↔ (w : V) ∈ quasiKernel F V := by
  simp only [mem_quasiKernel_iff]
  constructor
  · intro hw α β
    obtain ⟨γ, hγ⟩ := hw α β
    exact ⟨γ, congrArg Subtype.val hγ⟩
  · intro hw α β
    obtain ⟨γ, hγ⟩ := hw α β
    exact ⟨γ, Subtype.ext hγ⟩

/-- Every near-subspace `W` of a near-vector space `V` is itself a near-vector space over `F`. -/
instance instNearVectorSpace (W : NearSubspace F V) : NearVectorSpace F W where
  one_smul w := Subtype.ext (NearVectorSpace.one_smul (w : V))
  mul_smul α β w := Subtype.ext (NearVectorSpace.mul_smul α β (w : V))
  smul_add α u v := Subtype.ext (NearVectorSpace.smul_add α (u : V) (v : V))
  zero_smul w := Subtype.ext (NearVectorSpace.zero_smul (w : V))
  signElem_smul w := Subtype.ext (NearVectorSpace.signElem_smul (w : V))
  smul_free _ hv _ _ h := smul_free (Subtype.coe_ne_coe.mpr hv) (congrArg Subtype.val h)
  closure_quasiKernel := by
    rw [AddSubgroup.eq_top_iff']
    intro w
    have hw : (w : V) ∈ AddSubgroup.closure ((W : Set V) ∩ quasiKernel F V) := by
      rw [closure_inter_quasiKernel W]
      exact w.property
    have hle : AddSubgroup.closure ((W : Set V) ∩ quasiKernel F V) ≤
        (AddSubgroup.closure (quasiKernel F W)).map (AddSubgroupClass.subtype W) := by
      rw [AddSubgroup.closure_le]
      rintro x ⟨hxW, hxQ⟩
      exact ⟨⟨x, hxW⟩, AddSubgroup.subset_closure ((mem_quasiKernel_coe_iff W).mpr hxQ), rfl⟩
    obtain ⟨w', hw', hww'⟩ := hle hw
    have heq : w' = w := Subtype.ext hww'
    exact heq ▸ hw'

omit [ScalarGroup F] [NearVectorSpace F V] in
/-- The image of `quasiKernel F W` in `V` is `(W : Set V) ∩ quasiKernel F V`. -/
theorem quasiKernel_coe (W : NearSubspace F V) :
    Subtype.val '' quasiKernel F W = (W : Set V) ∩ quasiKernel F V := by
  ext x
  simp only [Set.mem_image, mem_quasiKernel_coe_iff, Set.mem_inter_iff, SetLike.mem_coe]
  exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ ⟨w.property, hw⟩, fun ⟨hxW, hxQ⟩ ↦ ⟨⟨x, hxW⟩, hxQ, rfl⟩⟩

/-- Induced addition at a nonzero quasi-kernel vector `w : W` agrees with induced addition at
`(w : V)` in the ambient space `V`. -/
theorem addAt_coe (W : NearSubspace F V) {w : W} (hw : w ∈ quasiKernel F W) (hw0 : w ≠ 0)
    (α β : F) : addAt F w α β = addAt F (w : V) α β := by
  symm
  rw [addAt_eq_iff ((mem_quasiKernel_coe_iff W).mp hw) (Subtype.coe_ne_coe.mpr hw0)]
  exact (congrArg Subtype.val (addAt_spec hw hw0 α β)).symm

end AndresSubspaceTheorem

end NearSubspace

/-! ### 4. Nontrivial concrete witness -/

namespace NearVectorSpace

/-- Canonical near-vector space structure on `ℚ × ℚ` over `ℚ` obtained from its `ℚ`-module
structure via `NearVectorSpace.ofModule`. -/
theorem ratProd : NearVectorSpace ℚ (ℚ × ℚ) :=
  ofModule (D := ℚ) (V := ℚ × ℚ)

section RatProdWitness

local instance instRatProd : NearVectorSpace ℚ (ℚ × ℚ) := ratProd

/-- In `ℚ × ℚ` over `ℚ`, the induced addition at every nonzero vector recovers usual rational
addition. -/
theorem ratProd_addAt {u : ℚ × ℚ} (hu0 : u ≠ 0) (α β : ℚ) :
    addAt ℚ u α β = α + β := by
  have hu : u ∈ quasiKernel ℚ (ℚ × ℚ) := by
    rw [quasiKernel_eq_univ_of_module (D := ℚ) (V := ℚ × ℚ)]
    trivial
  rw [addAt_eq_iff hu hu0, _root_.add_smul]

/-- The near-subspace of `ℚ × ℚ` spanned by `(1, 0)` is strictly intermediate between `⊥` and
`⊤`. -/
theorem ratProd_span_strictly_intermediate :
    let W : NearSubspace ℚ (ℚ × ℚ) := NearSubspace.span ℚ {(1, 0)}
    W ≠ ⊥ ∧ W ≠ ⊤ := by
  intro W
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : ((1, 0) : ℚ × ℚ) ∈ W := NearSubspace.subset_span rfl
    rw [hbot, NearSubspace.mem_bot] at hmem
    simp at hmem
  · have hmem : ((0, 1) : ℚ × ℚ) ∈ W := by rw [htop]; trivial
    rw [← NearSubspace.mem_toAddSubgroup, NearSubspace.toAddSubgroup_span] at hmem
    let H₀ : AddSubgroup (ℚ × ℚ) :=
      { carrier := {x : ℚ × ℚ | x.2 = 0}
        zero_mem' := rfl
        add_mem' := fun {a b} ha hb ↦ by
          change a.2 + b.2 = 0
          change a.2 = 0 at ha
          change b.2 = 0 at hb
          rw [ha, hb, add_zero]
        neg_mem' := fun {a} ha ↦ by
          change -a.2 = 0
          change a.2 = 0 at ha
          rw [ha, neg_zero] }
    have hle : AddSubgroup.closure {y : ℚ × ℚ | ∃ α : ℚ, ∃ v ∈ ({(1, 0)} : Set (ℚ × ℚ)),
        α • v = y} ≤ H₀ := by
      rw [AddSubgroup.closure_le]
      rintro y ⟨α, v, hv, rfl⟩
      simp only [Set.mem_singleton_iff] at hv
      subst hv
      exact mul_zero α
    have h01 : ((0, 1) : ℚ × ℚ).2 = 0 := hle hmem
    exact one_ne_zero h01

end RatProdWitness

end NearVectorSpace
