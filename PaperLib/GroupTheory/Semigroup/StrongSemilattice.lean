module

public import PaperLib.GroupTheory.Semigroup.GreenRelations

/-!
# Semilattice Decompositions and Strong Semilattices of Semigroups

Semilattice decompositions and strong semilattices of semigroups
$\mathcal{S}(Y; S_\alpha; \phi_{\alpha,\beta})$ over an arbitrary meet-semilattice $Y$:
1. `Semigroup.InfSemigroup`: commutative idempotent inverse semigroup on $Y$ ($a * b = a \sqcap b$).
2. `Semigroup.SemilatticeDecomp` and `Semigroup.IsSemilatticePartition`: homomorphic semilattice
   decompositions, fibers, fullness, and equivalence with semilattice partitions.
3. `Semigroup.StrongSemilatticeBundle` and `Semigroup.StrongSemilattice`: functorial connecting
   homomorphisms, restriction to invariant subsemigroups, total semigroup structure, fiber
   embeddings, idempotents, and `InverseSemigroup` + Green's $\mathcal{R}/\mathcal{L}/\mathcal{H}$
   characterizations when fibers are inverse semigroups.
4. `Semigroup.SemilatticeDecomp.IsMonoidDecomp`: automatic strongness when every fiber has a
   two-sided identity and the set of fiber identities is closed under multiplication.
5. `[Nontrivial]` positive, negative, and sharpness witnesses on `Bool`, `Multiplicative ℤ`,
   `InverseSemigroup.PartialPerm ℕ`, and `Option ℤ`.

## Main declarations

- `Semigroup.InfSemigroup`, `Semigroup.InfSemigroup.instCommSemigroup`,
  `Semigroup.InfSemigroup.instInverseSemigroup`,
  `Semigroup.InfSemigroup.orderIsoEquivMulEquiv`.
- `Semigroup.SemilatticeDecomp`, `Semigroup.SemilatticeDecomp.fiber`,
  `Semigroup.SemilatticeDecomp.IsFull`, `Semigroup.IsSemilatticePartition`,
  `Semigroup.SemilatticeDecomp.ofPartition`,
  `Semigroup.SemilatticeDecomp.isSemilatticePartition_fiber`.
- `Semigroup.StrongSemilatticeBundle`, `Semigroup.StrongSemilatticeBundle.restrict`,
  `Semigroup.StrongSemilatticeBundle.const`, `Semigroup.StrongSemilattice`,
  `Semigroup.StrongSemilattice.instSemigroup`, `Semigroup.StrongSemilattice.of`,
  `Semigroup.StrongSemilattice.semilatticeDecomp`,
  `Semigroup.StrongSemilattice.isIdempotentElem_iff`,
  `Semigroup.StrongSemilattice.instInverseSemigroup`,
  `Semigroup.StrongSemilattice.greenR_iff`, `Semigroup.StrongSemilattice.greenL_iff`,
  `Semigroup.StrongSemilattice.greenH_iff`.
- `Semigroup.SemilatticeDecomp.IsFiberId`, `Semigroup.SemilatticeDecomp.IsMonoidDecomp`,
  `Semigroup.SemilatticeDecomp.IsMonoidDecomp.id`,
  `Semigroup.SemilatticeDecomp.IsMonoidDecomp.idSubsemigroup`,
  `Semigroup.SemilatticeDecomp.IsMonoidDecomp.idMulEquivInfSemigroup`,
  `Semigroup.SemilatticeDecomp.IsMonoidDecomp.mul_id_comm`,
  `Semigroup.SemilatticeDecomp.IsMonoidDecomp.fiberMonoid`,
  `Semigroup.SemilatticeDecomp.IsMonoidDecomp.connectingMap`,
  `Semigroup.SemilatticeDecomp.IsMonoidDecomp.strongBundle`,
  `Semigroup.SemilatticeDecomp.IsMonoidDecomp.mulEquivStrongSemilattice`,
  `Semigroup.IsSemilatticePartition.isMonoidDecomp_ofPartition`.
-/

public section

namespace Semigroup

/-! ### 1. Meet-Semilattice as a Semigroup -/

/-- Wrapper equipping a type `Y` with the binary meet multiplication `a * b = ⟨a.val ⊓ b.val⟩`. -/
@[ext] structure InfSemigroup (Y : Type*) where
  /-- The underlying element of `Y`. -/
  val : Y

namespace InfSemigroup

/-- `InfSemigroup Y` inherits `Nonempty` from `Y`. -/
instance instNonempty {Y : Type*} [Nonempty Y] : Nonempty (InfSemigroup Y) :=
  Nonempty.map InfSemigroup.mk ‹Nonempty Y›

/-- `InfSemigroup Y` inherits `Nontrivial` from `Y`. -/
instance instNontrivial {Y : Type*} [Nontrivial Y] : Nontrivial (InfSemigroup Y) :=
  let ⟨a, b, hab⟩ := exists_pair_ne Y; ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩

/-- Trivial involution `star = id` on `InfSemigroup Y`. -/
instance instStar {Y : Type*} : Star (InfSemigroup Y) := ⟨id⟩

@[simp, grind =] lemma star_eq {Y : Type*} (a : InfSemigroup Y) : star a = a := rfl

section SemilatticeInf
variable {Y : Type*} [SemilatticeInf Y]

/-- Commutative semigroup structure on `InfSemigroup Y` given by binary meet. -/
instance instCommSemigroup : CommSemigroup (InfSemigroup Y) where
  mul a b := ⟨a.val ⊓ b.val⟩
  mul_assoc a b c := InfSemigroup.ext (inf_assoc a.val b.val c.val)
  mul_comm a b := InfSemigroup.ext (inf_comm a.val b.val)

@[simp, grind =] lemma mul_val (a b : InfSemigroup Y) : (a * b).val = a.val ⊓ b.val := rfl

/-- Every element of `InfSemigroup Y` is idempotent. -/
theorem isIdempotentElem (a : InfSemigroup Y) : IsIdempotentElem a :=
  InfSemigroup.ext (inf_idem a.val)

/-- Every element of `InfSemigroup Y` belongs to `InverseSemigroup.idempotents`. -/
theorem mem_idempotents (a : InfSemigroup Y) :
    a ∈ InverseSemigroup.idempotents (InfSemigroup Y) := a.isIdempotentElem

/-- Involutive star-semigroup structure on `InfSemigroup Y`. -/
instance instStarMul : StarMul (InfSemigroup Y) where
  star_involutive _ := rfl
  star_mul a b := mul_comm a b

/-- Every meet-semilattice `InfSemigroup Y` is an `InverseSemigroup` with `star = id`. -/
instance instInverseSemigroup : InverseSemigroup (InfSemigroup Y) where
  mul_star_mul_self a := InfSemigroup.ext (by simp only [mul_val, star_eq, inf_idem])
  comm_of_idempotent _ _ := mul_comm _ _

/-- In `InfSemigroup Y`, `a * b = a` holds iff `a.val ≤ b.val`. -/
theorem mul_eq_left_iff {a b : InfSemigroup Y} : a * b = a ↔ a.val ≤ b.val := by
  rw [InfSemigroup.ext_iff, mul_val, inf_eq_left]

/-- In `InfSemigroup Y`, `a * b = b` holds iff `b.val ≤ a.val`. -/
theorem mul_eq_right_iff {a b : InfSemigroup Y} : a * b = b ↔ b.val ≤ a.val := by
  rw [InfSemigroup.ext_iff, mul_val, inf_eq_right]

end SemilatticeInf

section OrderIsoMulEquiv
variable {Y₁ Y₂ : Type*} [SemilatticeInf Y₁] [SemilatticeInf Y₂]

/-- Order isomorphisms between meet-semilattices correspond bijectively to multiplicative
equivalences between their associated inverse semigroups `InfSemigroup`. -/
@[expose] def orderIsoEquivMulEquiv : (Y₁ ≃o Y₂) ≃ (InfSemigroup Y₁ ≃* InfSemigroup Y₂) where
  toFun e :=
    { toFun := fun a ↦ ⟨e a.val⟩
      invFun := fun b ↦ ⟨e.symm b.val⟩
      left_inv := fun a ↦ InfSemigroup.ext (e.symm_apply_apply a.val)
      right_inv := fun b ↦ InfSemigroup.ext (e.apply_symm_apply b.val)
      map_mul' := fun a b ↦ InfSemigroup.ext (map_inf e a.val b.val) }
  invFun f :=
    { toFun := fun x ↦ (f ⟨x⟩).val
      invFun := fun y ↦ (f.symm ⟨y⟩).val
      left_inv := fun x ↦ congrArg val (f.symm_apply_apply ⟨x⟩)
      right_inv := fun y ↦ congrArg val (f.apply_symm_apply ⟨y⟩)
      map_rel_iff' := by
        intro a b
        change (f ⟨a⟩).val ≤ (f ⟨b⟩).val ↔ a ≤ b
        rw [← inf_eq_left, ← inf_eq_left, ← mul_val, ← map_mul,
          ← InfSemigroup.ext_iff, f.apply_eq_iff_eq]
        simp only [InfSemigroup.ext_iff, mul_val] }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =] lemma orderIsoEquivMulEquiv_apply (e : Y₁ ≃o Y₂) (a : InfSemigroup Y₁) :
    orderIsoEquivMulEquiv e a = ⟨e a.val⟩ := rfl

@[simp, grind =] lemma orderIsoEquivMulEquiv_symm_apply
    (f : InfSemigroup Y₁ ≃* InfSemigroup Y₂) (x : Y₁) :
    orderIsoEquivMulEquiv.symm f x = (f ⟨x⟩).val := rfl

end OrderIsoMulEquiv
end InfSemigroup

/-! ### 2. Semilattice Decompositions and Partitions -/

/-- A semilattice decomposition of $S$ over $Y$: a homomorphism $S \to_{\mathrm{n}*}
\mathrm{InfSemigroup}\, Y$. -/
@[ext] structure SemilatticeDecomp (S Y : Type*) [Semigroup S] [SemilatticeInf Y] where
  /-- The underlying semigroup homomorphism from $S$ to `InfSemigroup Y`. -/
  toInf : S →ₙ* InfSemigroup Y

/-- A family $F_\alpha \le S$ is a *semilattice partition* of $S$ over $Y$ if it is pairwise
disjoint, covers $S$, and satisfies $F_\alpha F_\beta \subseteq F_{\alpha \sqcap \beta}$. -/
@[expose] def IsSemilatticePartition {S Y : Type*} [Semigroup S] [SemilatticeInf Y]
    (F : Y → Subsemigroup S) : Prop :=
  (∀ ⦃α β : Y⦄, α ≠ β → Disjoint (F α : Set S) (F β : Set S)) ∧
    (∀ s : S, ∃ α : Y, s ∈ F α) ∧
    (∀ ⦃α β : Y⦄ ⦃a b : S⦄, a ∈ F α → b ∈ F β → a * b ∈ F (α ⊓ β))

lemma isSemilatticePartition_def {S Y : Type*} [Semigroup S] [SemilatticeInf Y]
    (F : Y → Subsemigroup S) :
    IsSemilatticePartition F =
      ((∀ ⦃α β : Y⦄, α ≠ β → Disjoint (F α : Set S) (F β : Set S)) ∧
        (∀ s : S, ∃ α : Y, s ∈ F α) ∧
        (∀ ⦃α β : Y⦄ ⦃a b : S⦄, a ∈ F α → b ∈ F β → a * b ∈ F (α ⊓ β))) := rfl

@[simp, grind =]
theorem isSemilatticePartition_iff {S Y : Type*} [Semigroup S] [SemilatticeInf Y]
    {F : Y → Subsemigroup S} :
    IsSemilatticePartition F ↔
      (∀ ⦃α β : Y⦄, α ≠ β → Disjoint (F α : Set S) (F β : Set S)) ∧
        (∀ s : S, ∃ α : Y, s ∈ F α) ∧
        (∀ ⦃α β : Y⦄ ⦃a b : S⦄, a ∈ F α → b ∈ F β → a * b ∈ F (α ⊓ β)) := Iff.rfl

namespace IsSemilatticePartition
variable {S Y : Type*} [Semigroup S] [SemilatticeInf Y] {F : Y → Subsemigroup S}
/-- Distinct fibers of a semilattice partition are disjoint. -/
lemma disjoint (hF : IsSemilatticePartition F) {α β : Y} (h : α ≠ β) :
    Disjoint (F α : Set S) (F β : Set S) := hF.1 h

/-- Every element of `S` belongs to some fiber of a semilattice partition. -/
lemma exists_mem (hF : IsSemilatticePartition F) (s : S) : ∃ α : Y, s ∈ F α := hF.2.1 s

/-- Multiplication maps $F_\alpha \times F_\beta$ into $F_{\alpha \sqcap \beta}$. -/
lemma mul_mem (hF : IsSemilatticePartition F) {α β : Y} {a b : S}
    (ha : a ∈ F α) (hb : b ∈ F β) : a * b ∈ F (α ⊓ β) := hF.2.2 ha hb

/-- Membership of the same element in two fibers forces the indices to coincide. -/
theorem eq_of_mem (hF : IsSemilatticePartition F) {α β : Y} {s : S}
    (ha : s ∈ F α) (hb : s ∈ F β) : α = β :=
  by_contra fun hne ↦ Set.disjoint_left.mp (hF.disjoint hne) ha hb

/-- Every element of `S` belongs to a unique fiber of a semilattice partition. -/
theorem existsUnique_mem (hF : IsSemilatticePartition F) (s : S) : ∃! α : Y, s ∈ F α :=
  let ⟨α, hα⟩ := hF.exists_mem s; ⟨α, hα, fun _ hβ ↦ hF.eq_of_mem hβ hα⟩
end IsSemilatticePartition

namespace SemilatticeDecomp
variable {S Y : Type*} [Semigroup S] [SemilatticeInf Y]

/-- The fiber subsemigroup $S_\alpha = \{s \in S \mid \mathrm{toInf}(s) = \alpha\}$ of `D`. -/
@[expose] def fiber (D : SemilatticeDecomp S Y) (α : Y) : Subsemigroup S where
  carrier := {s : S | (D.toInf s).val = α}
  mul_mem' {a b} ha hb := by
    change (D.toInf (a * b)).val = α
    rw [map_mul, InfSemigroup.mul_val, ha, hb, inf_idem]

lemma fiber_def (D : SemilatticeDecomp S Y) (α : Y) :
    (D.fiber α : Set S) = {s : S | (D.toInf s).val = α} := rfl

@[simp, grind =] theorem mem_fiber_iff (D : SemilatticeDecomp S Y) {α : Y} {s : S} :
    s ∈ D.fiber α ↔ (D.toInf s).val = α := Iff.rfl

/-- Every element `s : S` belongs to the fiber indexed by `(D.toInf s).val`. -/
lemma mem_fiber_self (D : SemilatticeDecomp S Y) (s : S) : s ∈ D.fiber (D.toInf s).val := rfl

/-- Multiplication sends `D.fiber α` and `D.fiber β` into `D.fiber (α ⊓ β)`. -/
theorem mul_mem_fiber (D : SemilatticeDecomp S Y) {α β : Y} {a b : S}
    (ha : a ∈ D.fiber α) (hb : b ∈ D.fiber β) : a * b ∈ D.fiber (α ⊓ β) := by
  rw [D.mem_fiber_iff, map_mul, InfSemigroup.mul_val, D.mem_fiber_iff.mp ha, D.mem_fiber_iff.mp hb]

/-- Distinct fibers of a semilattice decomposition are disjoint. -/
theorem fiber_disjoint (D : SemilatticeDecomp S Y) {α β : Y} (h : α ≠ β) :
    Disjoint (D.fiber α : Set S) (D.fiber β : Set S) :=
  Set.disjoint_left.mpr fun _ ha hb ↦ h ((D.mem_fiber_iff.mp ha).symm.trans (D.mem_fiber_iff.mp hb))

/-- Membership of the same element in two fibers forces their indices to be equal. -/
theorem eq_of_mem_fiber (D : SemilatticeDecomp S Y) {α β : Y} {s : S}
    (ha : s ∈ D.fiber α) (hb : s ∈ D.fiber β) : α = β :=
  (D.mem_fiber_iff.mp ha).symm.trans (D.mem_fiber_iff.mp hb)

/-- The fibers of a semilattice decomposition cover `S`. -/
theorem iUnion_fiber (D : SemilatticeDecomp S Y) : (⋃ α : Y, (D.fiber α : Set S)) = Set.univ :=
  Set.eq_univ_of_forall fun s ↦ Set.mem_iUnion.mpr ⟨(D.toInf s).val, D.mem_fiber_self s⟩

/-- A semilattice decomposition `D` is *full* if `D.toInf` is surjective onto `InfSemigroup Y`. -/
@[expose] def IsFull (D : SemilatticeDecomp S Y) : Prop := Function.Surjective D.toInf

lemma isFull_def (D : SemilatticeDecomp S Y) : D.IsFull = Function.Surjective D.toInf := rfl

@[simp, grind =] theorem isFull_iff (D : SemilatticeDecomp S Y) :
    D.IsFull ↔ ∀ α : Y, ∃ s : S, s ∈ D.fiber α :=
  ⟨fun h α ↦ let ⟨s, hs⟩ := h ⟨α⟩; ⟨s, congrArg InfSemigroup.val hs⟩,
    fun h ⟨α⟩ ↦ let ⟨s, hs⟩ := h α; ⟨s, InfSemigroup.ext hs⟩⟩

/-- Every fiber of a full semilattice decomposition is nonempty. -/
theorem IsFull.nonempty_fiber {D : SemilatticeDecomp S Y} (h : D.IsFull) (α : Y) :
    Nonempty (D.fiber α) := let ⟨s, hs⟩ := D.isFull_iff.mp h α; ⟨⟨s, hs⟩⟩

/-- The fiber family `D.fiber` of any semilattice decomposition is a semilattice partition. -/
theorem isSemilatticePartition_fiber (D : SemilatticeDecomp S Y) :
    IsSemilatticePartition D.fiber :=
  ⟨fun _ _ h ↦ D.fiber_disjoint h, fun s ↦ ⟨(D.toInf s).val, D.mem_fiber_self s⟩,
    fun _ _ _ _ ha hb ↦ D.mul_mem_fiber ha hb⟩

/-- Construct a `SemilatticeDecomp S Y` from a semilattice partition `F : Y → Subsemigroup S`. -/
@[expose] noncomputable def ofPartition {F : Y → Subsemigroup S} (hF : IsSemilatticePartition F) :
    SemilatticeDecomp S Y where
  toInf :=
    { toFun := fun s ↦ ⟨Classical.choose (hF.exists_mem s)⟩
      map_mul' := fun a b ↦ InfSemigroup.ext <|
        hF.eq_of_mem (Classical.choose_spec (hF.exists_mem (a * b)))
          (hF.mul_mem (Classical.choose_spec (hF.exists_mem a))
            (Classical.choose_spec (hF.exists_mem b))) }

@[simp] theorem toInf_ofPartition_val_iff {F : Y → Subsemigroup S}
    (hF : IsSemilatticePartition F) {s : S} {α : Y} :
    ((ofPartition hF).toInf s).val = α ↔ s ∈ F α :=
  ⟨fun h ↦ h ▸ Classical.choose_spec (hF.exists_mem s),
    fun hs ↦ hF.eq_of_mem (Classical.choose_spec (hF.exists_mem s)) hs⟩

/-- The fibers of `SemilatticeDecomp.ofPartition hF` recover the partition `F` exactly. -/
@[simp, grind =] theorem fiber_ofPartition {F : Y → Subsemigroup S}
    (hF : IsSemilatticePartition F) (α : Y) : (ofPartition hF).fiber α = F α :=
  Subsemigroup.ext fun _ ↦ toInf_ofPartition_val_iff hF

/-- `ofPartition hF` is full iff every member `F α` is nonempty. -/
theorem isFull_ofPartition_iff {F : Y → Subsemigroup S} (hF : IsSemilatticePartition F) :
    (ofPartition hF).IsFull ↔ ∀ α : Y, (F α : Set S).Nonempty := by
  simp only [isFull_iff, fiber_ofPartition, Set.Nonempty, SetLike.mem_coe]

/-- Recovering a decomposition from its own fiber partition yields the original decomposition. -/
@[simp] theorem ofPartition_fiber (D : SemilatticeDecomp S Y) :
    ofPartition D.isSemilatticePartition_fiber = D := by
  ext s; exact (toInf_ofPartition_val_iff D.isSemilatticePartition_fiber).mpr (D.mem_fiber_self s)

end SemilatticeDecomp

/-! ### 3. Strong Semilattices of Semigroups -/

/-- Connecting homomorphism bundle $\phi_{\alpha,\beta} : S_\alpha \to_{\mathrm{n}*} S_\beta$
($\beta \le \alpha$) for $\mathcal{S}(Y; S_\alpha; \phi_{\alpha,\beta})$. -/
structure StrongSemilatticeBundle (Y : Type*) [SemilatticeInf Y] (S : Y → Type*)
    [∀ α, Semigroup (S α)] where
  /-- Connecting homomorphism $\phi_{\alpha,\beta} : S_\alpha \to_{\mathrm{n}*} S_\beta$. -/
  map : ∀ ⦃α β : Y⦄, β ≤ α → S α →ₙ* S β
  /-- Identity law $\phi_{\alpha,\alpha} = \mathrm{id}_{S_\alpha}$. -/
  map_refl : ∀ (α : Y) (x : S α), map le_rfl x = x
  /-- Functoriality $\phi_{\beta,\gamma}(\phi_{\alpha,\beta}(x)) = \phi_{\alpha,\gamma}(x)$. -/
  map_comp : ∀ ⦃α β γ : Y⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : S α),
    map h₂ (map h₁ x) = map (h₂.trans h₁) x

attribute [simp, grind =] StrongSemilatticeBundle.map_refl StrongSemilatticeBundle.map_comp

namespace StrongSemilatticeBundle
/-- Restriction of a `StrongSemilatticeBundle` to a family of invariant fiber subsemigroups. -/
@[expose] def restrict {Y : Type*} [SemilatticeInf Y] {S : Y → Type*} [∀ α, Semigroup (S α)]
    (B : StrongSemilatticeBundle Y S) (T : ∀ α : Y, Subsemigroup (S α))
    (hT : ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃x : S α⦄, x ∈ T α → B.map h x ∈ T β) :
    StrongSemilatticeBundle Y (fun α ↦ T α) where
  map _ _ h :=
    { toFun := fun x ↦ ⟨B.map h x.val, hT h x.property⟩
      map_mul' := fun x y ↦ Subtype.ext (map_mul (B.map h) x.val y.val) }
  map_refl α x := Subtype.ext (B.map_refl α x.val)
  map_comp _ _ _ h₁ h₂ x := Subtype.ext (B.map_comp h₁ h₂ x.val)

@[simp, grind =] lemma restrict_map_val {Y : Type*} [SemilatticeInf Y] {S : Y → Type*}
    [∀ α, Semigroup (S α)] (B : StrongSemilatticeBundle Y S) (T : ∀ α : Y, Subsemigroup (S α))
    (hT : ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃x : S α⦄, x ∈ T α → B.map h x ∈ T β)
    {α β : Y} (h : β ≤ α) (x : T α) : ((B.restrict T hT).map h x : S β) = B.map h (x : S α) := rfl

/-- Constant strong semilattice bundle over $Y$ with fiber $S$ and identity connecting maps. -/
@[expose] def const (Y S : Type*) [SemilatticeInf Y] [Semigroup S] :
    StrongSemilatticeBundle Y (fun _ ↦ S) where
  map _ _ _ := MulHom.id S
  map_refl _ _ := rfl
  map_comp _ _ _ _ _ _ := rfl

@[simp, grind =] lemma const_map_apply {Y S : Type*} [SemilatticeInf Y] [Semigroup S]
    {α β : Y} (h : β ≤ α) (x : S) : (const Y S).map h x = x := rfl
end StrongSemilatticeBundle

/-- Total semigroup $\mathcal{S}(Y; S_\alpha; \phi_{\alpha,\beta})$ of a bundle `B`. -/
@[ext] structure StrongSemilattice {Y : Type*} [SemilatticeInf Y] {S : Y → Type*}
    [∀ α, Semigroup (S α)] (B : StrongSemilatticeBundle Y S) where
  /-- The semilattice index $\alpha \in Y$. -/
  idx : Y
  /-- The fiber element in $S_\alpha$. -/
  val : S idx

namespace StrongSemilattice
private lemma mul_heq {Y : Type*} {S : Y → Type*} [∀ α, Semigroup (S α)]
    {α β : Y} (h : α = β) {a₁ a₂ : S α} {b₁ b₂ : S β}
    (h₁ : HEq a₁ b₁) (h₂ : HEq a₂ b₂) : HEq (a₁ * a₂) (b₁ * b₂) := by
  subst h; cases h₁; cases h₂; rfl

section SemigroupStructure
variable {Y : Type*} [SemilatticeInf Y] {S : Y → Type*} [∀ α, Semigroup (S α)]
variable {B : StrongSemilatticeBundle Y S}
private lemma map_heq {α β γ : Y} (h₁ : β ≤ α) (h₂ : γ ≤ α) (h : β = γ) (x : S α) :
    HEq (B.map h₁ x) (B.map h₂ x) := by subst h; rfl

/-- Same-fiber elements of `StrongSemilattice B` are equal iff their fiber values coincide. -/
theorem mk_inj_iff {α : Y} {a b : S α} :
    (⟨α, a⟩ : StrongSemilattice B) = ⟨α, b⟩ ↔ a = b :=
  ⟨fun h ↦ by injection h, fun h ↦ congrArg (mk α) h⟩

/-- Multiplication on $\mathcal{S}(Y; S_\alpha; \phi_{\alpha,\beta})$. -/
instance instMul : Mul (StrongSemilattice B) :=
  ⟨fun x y ↦ ⟨x.idx ⊓ y.idx, B.map inf_le_left x.val * B.map inf_le_right y.val⟩⟩

@[simp, grind =] lemma mul_idx (x y : StrongSemilattice B) : (x * y).idx = x.idx ⊓ y.idx := rfl

@[simp, grind =] lemma mul_val (x y : StrongSemilattice B) :
    (x * y).val = B.map inf_le_left x.val * B.map inf_le_right y.val := rfl

/-- Semigroup structure on $\mathcal{S}(Y; S_\alpha; \phi_{\alpha,\beta})$. -/
instance instSemigroup : Semigroup (StrongSemilattice B) where
  mul_assoc x y z := by
    have hidx : (x.idx ⊓ y.idx) ⊓ z.idx = x.idx ⊓ (y.idx ⊓ z.idx) := inf_assoc _ _ _
    refine StrongSemilattice.ext hidx ?_
    simp only [mul_val, map_mul, B.map_comp, mul_assoc]
    exact mul_heq hidx (map_heq _ _ hidx x.val)
      (mul_heq hidx (map_heq _ _ hidx y.val) (map_heq _ _ hidx z.val))

/-- Multiplication in `StrongSemilattice B` when $\beta \le \alpha$. -/
theorem mul_of_le {α β : Y} (h : β ≤ α) (a : S α) (b : S β) :
    (⟨α, a⟩ : StrongSemilattice B) * ⟨β, b⟩ = ⟨β, B.map h a * b⟩ := by
  have hidx : α ⊓ β = β := inf_eq_right.mpr h
  refine StrongSemilattice.ext hidx ?_
  have hb : HEq (B.map (inf_le_right (a := α) (b := β)) b) b := by
    simpa only [B.map_refl] using map_heq (B := B) (inf_le_right (a := α) (b := β)) le_rfl hidx b
  exact mul_heq hidx (map_heq (inf_le_left (a := α) (b := β)) h hidx a) hb

/-- Multiplication in `StrongSemilattice B` when $\alpha \le \beta$. -/
theorem mul_of_ge {α β : Y} (h : α ≤ β) (a : S α) (b : S β) :
    (⟨α, a⟩ : StrongSemilattice B) * ⟨β, b⟩ = ⟨α, a * B.map h b⟩ := by
  have hidx : α ⊓ β = α := inf_eq_left.mpr h
  refine StrongSemilattice.ext hidx ?_
  have ha : HEq (B.map (inf_le_left (a := α) (b := β)) a) a := by
    simpa only [B.map_refl] using map_heq (B := B) (inf_le_left (a := α) (b := β)) le_rfl hidx a
  exact mul_heq hidx ha (map_heq (inf_le_right (a := α) (b := β)) h hidx b)

@[simp, grind =] theorem mk_mul_mk {α : Y} (a b : S α) :
    (⟨α, a⟩ : StrongSemilattice B) * ⟨α, b⟩ = ⟨α, a * b⟩ := by
  simpa only [B.map_refl] using mul_of_le (B := B) le_rfl a b

/-- Canonical semigroup embedding $S_\alpha \hookrightarrow \mathcal{S}(Y; S_\alpha;
\phi_{\alpha,\beta})$. -/
@[expose] def of (B : StrongSemilatticeBundle Y S) (α : Y) : S α →ₙ* StrongSemilattice B where
  toFun a := ⟨α, a⟩
  map_mul' a b := (mk_mul_mk a b).symm

lemma of_def (B : StrongSemilatticeBundle Y S) (α : Y) :
    of B α = ⟨fun a ↦ ⟨α, a⟩, fun a b ↦ (mk_mul_mk a b).symm⟩ := rfl

@[simp, grind =] lemma of_apply (B : StrongSemilatticeBundle Y S) (α : Y) (a : S α) :
    of B α a = ⟨α, a⟩ := rfl

/-- The canonical fiber embedding `StrongSemilattice.of B α` is injective. -/
theorem of_injective (B : StrongSemilatticeBundle Y S) (α : Y) :
    Function.Injective (of B α) := fun _ _ h ↦ mk_inj_iff.mp h

/-- Product of embedded elements with $\beta \le \alpha$. -/
theorem of_mul_of_le {α β : Y} (h : β ≤ α) (a : S α) (b : S β) :
    of B α a * of B β b = of B β (B.map h a * b) := mul_of_le h a b

/-- Product of embedded elements with $\alpha \le \beta$. -/
theorem of_mul_of_ge {α β : Y} (h : α ≤ β) (a : S α) (b : S β) :
    of B α a * of B β b = of B α (a * B.map h b) := mul_of_ge h a b

/-- Canonical embedding from a restricted strong semilattice into the ambient one. -/
@[expose] def restrictHom (B : StrongSemilatticeBundle Y S) (T : ∀ α : Y, Subsemigroup (S α))
    (hT : ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃x : S α⦄, x ∈ T α → B.map h x ∈ T β) :
    StrongSemilattice (B.restrict T hT) →ₙ* StrongSemilattice B where
  toFun x := ⟨x.idx, x.val.val⟩
  map_mul' _ _ := rfl

/-- The embedding `StrongSemilattice.restrictHom` is injective. -/
theorem restrictHom_injective (B : StrongSemilatticeBundle Y S) (T : ∀ α : Y, Subsemigroup (S α))
    (hT : ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃x : S α⦄, x ∈ T α → B.map h x ∈ T β) :
    Function.Injective (restrictHom B T hT) := by
  rintro ⟨α, a⟩ ⟨β, b⟩ h
  have hidx : α = β := congrArg idx h; cases hidx
  change (⟨α, (a : S α)⟩ : StrongSemilattice B) = ⟨α, (b : S α)⟩ at h
  exact congrArg (mk α) (Subtype.ext (mk_inj_iff.mp h))

/-- Canonical semilattice decomposition of `StrongSemilattice B` over `Y`. -/
@[expose] def semilatticeDecomp (B : StrongSemilatticeBundle Y S) :
    SemilatticeDecomp (StrongSemilattice B) Y where
  toInf := ⟨fun x ↦ ⟨x.idx⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma semilatticeDecomp_toInf (B : StrongSemilatticeBundle Y S)
    (x : StrongSemilattice B) : (semilatticeDecomp B).toInf x = ⟨x.idx⟩ := rfl

/-- Membership in the $\alpha$-fiber of `semilatticeDecomp B` is `x.idx = α`. -/
theorem mem_fiber_semilatticeDecomp_iff (B : StrongSemilatticeBundle Y S)
    {α : Y} {x : StrongSemilattice B} : x ∈ (semilatticeDecomp B).fiber α ↔ x.idx = α := Iff.rfl

/-- `semilatticeDecomp B` is full iff every fiber type `S α` is nonempty. -/
theorem isFull_semilatticeDecomp_iff (B : StrongSemilatticeBundle Y S) :
    (semilatticeDecomp B).IsFull ↔ ∀ α : Y, Nonempty (S α) := by
  rw [SemilatticeDecomp.isFull_iff]
  refine ⟨fun h α ↦ ?_, fun h α ↦ let ⟨a⟩ := h α; ⟨⟨α, a⟩, rfl⟩⟩
  obtain ⟨⟨β, b⟩, hβ⟩ := h α; cases (mem_fiber_semilatticeDecomp_iff B).mp hβ; exact ⟨b⟩

/-- Canonical isomorphism between `S α` and the $\alpha$-fiber of `semilatticeDecomp B`. -/
@[expose] def fiberMulEquiv (B : StrongSemilatticeBundle Y S) (α : Y) :
    S α ≃* (semilatticeDecomp B).fiber α where
  toFun a := ⟨⟨α, a⟩, rfl⟩
  invFun x := x.property ▸ x.val.val
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨β, b⟩, h⟩; cases h; rfl
  map_mul' a b := Subtype.ext (mk_mul_mk a b).symm

/-- An element of `StrongSemilattice B` is idempotent iff its fiber value is idempotent. -/
theorem isIdempotentElem_iff {x : StrongSemilattice B} :
    IsIdempotentElem x ↔ IsIdempotentElem x.val := by
  rcases x with ⟨α, a⟩
  change (⟨α, a⟩ : StrongSemilattice B) * ⟨α, a⟩ = ⟨α, a⟩ ↔ a * a = a
  rw [mk_mul_mk, mk_inj_iff]
end SemigroupStructure

section InverseSemigroupStructure
variable {Y : Type*} [SemilatticeInf Y] {S : Y → Type*} [∀ α, InverseSemigroup (S α)]
variable {B : StrongSemilatticeBundle Y S}
/-- Fiberwise involution `star ⟨α, a⟩ = ⟨α, star a⟩` on `StrongSemilattice B`. -/
instance instStar : Star (StrongSemilattice B) := ⟨fun x ↦ ⟨x.idx, star x.val⟩⟩

@[simp, grind =] lemma star_idx (x : StrongSemilattice B) : (star x).idx = x.idx := rfl

@[simp, grind =] lemma star_val (x : StrongSemilattice B) : (star x).val = star x.val := rfl

/-- Involutive star-semigroup structure on a strong semilattice of inverse semigroups. -/
instance instStarMul : StarMul (StrongSemilattice B) where
  star_involutive x := by rcases x with ⟨α, a⟩; exact congrArg (mk α) (star_star a)
  star_mul x y := by
    have hidx : x.idx ⊓ y.idx = y.idx ⊓ x.idx := inf_comm x.idx y.idx
    refine StrongSemilattice.ext hidx ?_
    change HEq (star (B.map inf_le_left x.val * B.map inf_le_right y.val))
      (B.map inf_le_left (star y.val) * B.map inf_le_right (star x.val))
    rw [star_mul, ← InverseSemigroup.map_star, ← InverseSemigroup.map_star]
    exact mul_heq hidx (map_heq _ _ hidx (star y.val)) (map_heq _ _ hidx (star x.val))

/-- A strong semilattice of inverse semigroups is an `InverseSemigroup`. -/
instance instInverseSemigroup : InverseSemigroup (StrongSemilattice B) where
  mul_star_mul_self x := by
    rcases x with ⟨α, a⟩
    change (⟨α, a⟩ : StrongSemilattice B) * ⟨α, star a⟩ * ⟨α, a⟩ = ⟨α, a⟩
    rw [mk_mul_mk, mk_mul_mk, InverseSemigroup.mul_star_mul_self]
  comm_of_idempotent {e f} he hf := by
    have hev : IsIdempotentElem e.val := isIdempotentElem_iff.mp he
    have hfv : IsIdempotentElem f.val := isIdempotentElem_iff.mp hf
    have he_map : B.map (inf_le_left : e.idx ⊓ f.idx ≤ e.idx) e.val *
        B.map inf_le_left e.val = B.map inf_le_left e.val := by rw [← map_mul, hev.eq]
    have hf_map : B.map (inf_le_right : e.idx ⊓ f.idx ≤ f.idx) f.val *
        B.map inf_le_right f.val = B.map inf_le_right f.val := by rw [← map_mul, hfv.eq]
    have hidx : e.idx ⊓ f.idx = f.idx ⊓ e.idx := inf_comm e.idx f.idx
    refine StrongSemilattice.ext hidx ?_
    change HEq (B.map inf_le_left e.val * B.map inf_le_right f.val)
      (B.map inf_le_left f.val * B.map inf_le_right e.val)
    rw [InverseSemigroup.comm_of_idempotent he_map hf_map]
    exact mul_heq hidx (map_heq _ _ hidx f.val) (map_heq _ _ hidx e.val)

/-- Idempotents of `StrongSemilattice B` are elements with idempotent fiber values. -/
theorem mem_idempotents_iff {x : StrongSemilattice B} :
    x ∈ InverseSemigroup.idempotents (StrongSemilattice B) ↔
      x.val ∈ InverseSemigroup.idempotents (S x.idx) := isIdempotentElem_iff

/-- In `StrongSemilattice B`, $x \mathrel{\mathcal{R}} y$ iff $x, y$ share a fiber and are
$\mathcal{R}$-related there. -/
theorem greenR_iff {x y : StrongSemilattice B} :
    GreenR x y ↔ ∃ h : x.idx = y.idx, GreenR (h ▸ x.val) y.val := by
  rcases x with ⟨α, a⟩; rcases y with ⟨β, b⟩
  rw [InverseSemigroup.greenR_iff_mul_star_eq]
  change (⟨α, a⟩ : StrongSemilattice B) * ⟨α, star a⟩ = ⟨β, b⟩ * ⟨β, star b⟩ ↔ _
  rw [mk_mul_mk, mk_mul_mk]
  refine ⟨fun h ↦ ?_, fun ⟨hidx, hR⟩ ↦ ?_⟩
  · have hidx : α = β := congrArg idx h; cases hidx
    exact ⟨rfl, InverseSemigroup.greenR_iff_mul_star_eq.mpr (mk_inj_iff.mp h)⟩
  · dsimp only at hidx hR; cases hidx
    exact mk_inj_iff.mpr (InverseSemigroup.greenR_iff_mul_star_eq.mp hR)

/-- In `StrongSemilattice B`, $x \mathrel{\mathcal{L}} y$ iff $x, y$ share a fiber and are
$\mathcal{L}$-related there. -/
theorem greenL_iff {x y : StrongSemilattice B} :
    GreenL x y ↔ ∃ h : x.idx = y.idx, GreenL (h ▸ x.val) y.val := by
  rcases x with ⟨α, a⟩; rcases y with ⟨β, b⟩
  rw [InverseSemigroup.greenL_iff_star_mul_eq]
  change (⟨α, star a⟩ : StrongSemilattice B) * ⟨α, a⟩ = ⟨β, star b⟩ * ⟨β, b⟩ ↔ _
  rw [mk_mul_mk, mk_mul_mk]
  refine ⟨fun h ↦ ?_, fun ⟨hidx, hL⟩ ↦ ?_⟩
  · have hidx : α = β := congrArg idx h; cases hidx
    exact ⟨rfl, InverseSemigroup.greenL_iff_star_mul_eq.mpr (mk_inj_iff.mp h)⟩
  · dsimp only at hidx hL; cases hidx
    exact mk_inj_iff.mpr (InverseSemigroup.greenL_iff_star_mul_eq.mp hL)

/-- In `StrongSemilattice B`, $x \mathrel{\mathcal{H}} y$ iff $x, y$ share a fiber and are
$\mathcal{H}$-related there. -/
theorem greenH_iff {x y : StrongSemilattice B} :
    GreenH x y ↔ ∃ h : x.idx = y.idx, GreenH (h ▸ x.val) y.val := by
  refine ⟨fun h ↦ ?_, fun ⟨hidx, hL, hR⟩ ↦ ⟨greenL_iff.mpr ⟨hidx, hL⟩, greenR_iff.mpr ⟨hidx, hR⟩⟩⟩
  obtain ⟨hidx, hL⟩ := greenL_iff.mp h.greenL
  obtain ⟨_, hR⟩ := greenR_iff.mp h.greenR
  exact ⟨hidx, hL, hR⟩

/-- Elements related by $\mathcal{R}$ in `StrongSemilattice B` share an index. -/
theorem idx_eq_of_greenR {x y : StrongSemilattice B} (h : GreenR x y) : x.idx = y.idx :=
  (greenR_iff.mp h).1

/-- Elements related by $\mathcal{L}$ in `StrongSemilattice B` share an index. -/
theorem idx_eq_of_greenL {x y : StrongSemilattice B} (h : GreenL x y) : x.idx = y.idx :=
  (greenL_iff.mp h).1

/-- Within $S_\alpha$, $\mathcal{R}$ agrees with $\mathcal{R}$ in `StrongSemilattice B`. -/
theorem greenR_of_iff {α : Y} {a b : S α} : GreenR (of B α a) (of B α b) ↔ GreenR a b := by
  simp only [of_apply, greenR_iff, exists_true_left]

/-- Within $S_\alpha$, $\mathcal{L}$ agrees with $\mathcal{L}$ in `StrongSemilattice B`. -/
theorem greenL_of_iff {α : Y} {a b : S α} : GreenL (of B α a) (of B α b) ↔ GreenL a b := by
  simp only [of_apply, greenL_iff, exists_true_left]

/-- Within $S_\alpha$, $\mathcal{H}$ agrees with $\mathcal{H}$ in `StrongSemilattice B`. -/
theorem greenH_of_iff {α : Y} {a b : S α} : GreenH (of B α a) (of B α b) ↔ GreenH a b := by
  simp only [of_apply, greenH_iff, exists_true_left]
end InverseSemigroupStructure
end StrongSemilattice

/-! ### 4. Automatic Strongness for Monoid Semilattice Decompositions -/

namespace SemilatticeDecomp
section MonoidDecomp
variable {S Y : Type*} [Semigroup S] [SemilatticeInf Y]
/-- An element `e : S` is a *fiber identity* for `D.fiber α` if `e ∈ D.fiber α` and `e` acts as a
two-sided identity on `D.fiber α`. -/
@[expose] def IsFiberId (D : SemilatticeDecomp S Y) (α : Y) (e : S) : Prop :=
  e ∈ D.fiber α ∧ ∀ a ∈ D.fiber α, e * a = a ∧ a * e = a

lemma isFiberId_def (D : SemilatticeDecomp S Y) (α : Y) (e : S) :
    D.IsFiberId α e = (e ∈ D.fiber α ∧ ∀ a ∈ D.fiber α, e * a = a ∧ a * e = a) := rfl

@[simp, grind =] theorem isFiberId_iff (D : SemilatticeDecomp S Y) {α : Y} {e : S} :
    D.IsFiberId α e ↔ e ∈ D.fiber α ∧ ∀ a ∈ D.fiber α, e * a = a ∧ a * e = a := Iff.rfl

/-- A decomposition `D` is a *monoid semilattice decomposition* if every fiber has a two-sided
identity and the set of fiber identities is closed under multiplication. -/
@[expose] def IsMonoidDecomp (D : SemilatticeDecomp S Y) : Prop :=
  (∀ α : Y, ∃ e : S, D.IsFiberId α e) ∧
    (∀ ⦃α β : Y⦄ ⦃e₁ e₂ : S⦄, D.IsFiberId α e₁ → D.IsFiberId β e₂ →
      D.IsFiberId (α ⊓ β) (e₁ * e₂))

lemma isMonoidDecomp_def (D : SemilatticeDecomp S Y) :
    D.IsMonoidDecomp =
      ((∀ α : Y, ∃ e : S, D.IsFiberId α e) ∧
        (∀ ⦃α β : Y⦄ ⦃e₁ e₂ : S⦄, D.IsFiberId α e₁ → D.IsFiberId β e₂ →
          D.IsFiberId (α ⊓ β) (e₁ * e₂))) := rfl

@[simp, grind =] theorem isMonoidDecomp_iff (D : SemilatticeDecomp S Y) :
    D.IsMonoidDecomp ↔
      (∀ α : Y, ∃ e : S, D.IsFiberId α e) ∧
        (∀ ⦃α β : Y⦄ ⦃e₁ e₂ : S⦄, D.IsFiberId α e₁ → D.IsFiberId β e₂ →
          D.IsFiberId (α ⊓ β) (e₁ * e₂)) := Iff.rfl

/-- Equivalent formulation of `IsMonoidDecomp` via closure of $\{e_\alpha : \alpha \in Y\}$ under
multiplication. -/
theorem isMonoidDecomp_iff_exists_mul (D : SemilatticeDecomp S Y) :
    D.IsMonoidDecomp ↔
      (∀ α : Y, ∃ e : S, D.IsFiberId α e) ∧
        (∀ ⦃e₁ e₂ : S⦄, (∃ α : Y, D.IsFiberId α e₁) → (∃ β : Y, D.IsFiberId β e₂) →
          ∃ γ : Y, D.IsFiberId γ (e₁ * e₂)) := by
  refine ⟨fun ⟨hid, hmul⟩ ↦ ⟨hid, fun _ _ ⟨α, h₁⟩ ⟨β, h₂⟩ ↦ ⟨α ⊓ β, hmul h₁ h₂⟩⟩,
    fun ⟨hid, hmul⟩ ↦ ⟨hid, fun α β e₁ e₂ h₁ h₂ ↦ ?_⟩⟩
  obtain ⟨γ, hγ⟩ := hmul ⟨α, h₁⟩ ⟨β, h₂⟩
  exact (D.eq_of_mem_fiber hγ.1 (D.mul_mem_fiber h₁.1 h₂.1)) ▸ hγ

namespace IsMonoidDecomp
variable {D : SemilatticeDecomp S Y}
/-- The unique two-sided identity $e_\alpha$ of the fiber `D.fiber α`. -/
@[expose] noncomputable def id (hM : D.IsMonoidDecomp) (α : Y) : S := Classical.choose (hM.1 α)

/-- Specification of `IsMonoidDecomp.id α` as a fiber identity of `D.fiber α`. -/
lemma id_spec (hM : D.IsMonoidDecomp) (α : Y) : D.IsFiberId α (hM.id α) :=
  Classical.choose_spec (hM.1 α)

/-- The fiber identity `hM.id α` lies in `D.fiber α`. -/
theorem id_mem_fiber (hM : D.IsMonoidDecomp) (α : Y) : hM.id α ∈ D.fiber α := (hM.id_spec α).1

/-- Left identity law for `hM.id α` on `D.fiber α`. -/
theorem id_mul_of_mem_fiber (hM : D.IsMonoidDecomp) {α : Y} {a : S} (ha : a ∈ D.fiber α) :
    hM.id α * a = a := ((hM.id_spec α).2 a ha).1

/-- Right identity law for `hM.id α` on `D.fiber α`. -/
theorem mul_id_of_mem_fiber (hM : D.IsMonoidDecomp) {α : Y} {a : S} (ha : a ∈ D.fiber α) :
    a * hM.id α = a := ((hM.id_spec α).2 a ha).2

/-- Uniqueness of the fiber identity in `D.fiber α`. -/
theorem id_unique (hM : D.IsMonoidDecomp) {α : Y} {e : S} (he : D.IsFiberId α e) :
    e = hM.id α := (hM.mul_id_of_mem_fiber he.1).symm.trans (he.2 (hM.id α) (hM.id_mem_fiber α)).1

/-- Every fiber identity `hM.id α` is idempotent. -/
theorem id_isIdempotentElem (hM : D.IsMonoidDecomp) (α : Y) : IsIdempotentElem (hM.id α) :=
  hM.id_mul_of_mem_fiber (hM.id_mem_fiber α)

/-- Multiplication of fiber identities corresponds to binary meet in `Y`. -/
@[simp, grind =] theorem id_mul_id (hM : D.IsMonoidDecomp) (α β : Y) :
    hM.id α * hM.id β = hM.id (α ⊓ β) := hM.id_unique (hM.2 (hM.id_spec α) (hM.id_spec β))

/-- Distinct indices yield distinct fiber identities. -/
theorem id_injective (hM : D.IsMonoidDecomp) : Function.Injective hM.id :=
  fun _ _ h ↦ D.eq_of_mem_fiber (hM.id_mem_fiber _) (h ▸ hM.id_mem_fiber _)

/-- Every monoid semilattice decomposition is full. -/
theorem isFull (hM : D.IsMonoidDecomp) : D.IsFull :=
  D.isFull_iff.mpr fun α ↦ ⟨hM.id α, hM.id_mem_fiber α⟩

/-- The subsemigroup $E = \{e_\alpha : \alpha \in Y\} \le S$ of fiber identities. -/
@[expose] noncomputable def idSubsemigroup (hM : D.IsMonoidDecomp) : Subsemigroup S where
  carrier := Set.range hM.id
  mul_mem' := by rintro _ _ ⟨α, rfl⟩ ⟨β, rfl⟩; exact ⟨α ⊓ β, (hM.id_mul_id α β).symm⟩

lemma idSubsemigroup_def (hM : D.IsMonoidDecomp) :
    (hM.idSubsemigroup : Set S) = Set.range hM.id := rfl

@[simp, grind =] theorem mem_idSubsemigroup_iff (hM : D.IsMonoidDecomp) {s : S} :
    s ∈ hM.idSubsemigroup ↔ ∃ α : Y, hM.id α = s := Iff.rfl

/-- Membership in `hM.idSubsemigroup` is equivalent to satisfying `D.IsFiberId α s`. -/
theorem mem_idSubsemigroup_iff_isFiberId (hM : D.IsMonoidDecomp) {s : S} :
    s ∈ hM.idSubsemigroup ↔ ∃ α : Y, D.IsFiberId α s :=
  ⟨fun ⟨α, hα⟩ ↦ ⟨α, hα ▸ hM.id_spec α⟩, fun ⟨α, hα⟩ ↦ ⟨α, (hM.id_unique hα).symm⟩⟩

/-- The subsemigroup of fiber identities $E$ is isomorphic to `InfSemigroup Y`. -/
@[expose] noncomputable def idMulEquivInfSemigroup (hM : D.IsMonoidDecomp) :
    hM.idSubsemigroup ≃* InfSemigroup Y where
  toFun e := D.toInf e.val
  invFun y := ⟨hM.id y.val, ⟨y.val, rfl⟩⟩
  left_inv := by
    rintro ⟨_, α, rfl⟩
    exact Subtype.ext (congrArg hM.id (D.mem_fiber_iff.mp (hM.id_mem_fiber α)))
  right_inv y := InfSemigroup.ext (D.mem_fiber_iff.mp (hM.id_mem_fiber y.val))
  map_mul' e₁ e₂ := map_mul D.toInf e₁.val e₂.val

@[simp, grind =] lemma idMulEquivInfSemigroup_apply (hM : D.IsMonoidDecomp)
    (e : hM.idSubsemigroup) : hM.idMulEquivInfSemigroup e = D.toInf e.val := rfl

@[simp, grind =] lemma idMulEquivInfSemigroup_symm_apply_val (hM : D.IsMonoidDecomp)
    (y : InfSemigroup Y) : (hM.idMulEquivInfSemigroup.symm y : S) = hM.id y.val := rfl

private lemma mul_id_comm_of_le (hM : D.IsMonoidDecomp) {α β : Y} {a : S}
    (ha : a ∈ D.fiber α) (h : β ≤ α) : a * hM.id β = hM.id β * a := by
  have hae : a * hM.id β ∈ D.fiber β := by
    simpa only [inf_eq_right.mpr h] using D.mul_mem_fiber ha (hM.id_mem_fiber β)
  have hea : hM.id β * a ∈ D.fiber β := by
    simpa only [inf_eq_left.mpr h] using D.mul_mem_fiber (hM.id_mem_fiber β) ha
  calc a * hM.id β = hM.id β * (a * hM.id β) := (hM.id_mul_of_mem_fiber hae).symm
    _ = (hM.id β * a) * hM.id β := (mul_assoc _ _ _).symm
    _ = hM.id β * a := hM.mul_id_of_mem_fiber hea

/-- Every fiber identity `hM.id γ` is central in `S`. -/
theorem mul_id_comm (hM : D.IsMonoidDecomp) (s : S) (γ : Y) : s * hM.id γ = hM.id γ * s := by
  set α : Y := (D.toInf s).val
  have hs : s ∈ D.fiber α := D.mem_fiber_self s
  have hsγ : s * hM.id γ ∈ D.fiber (α ⊓ γ) := D.mul_mem_fiber hs (hM.id_mem_fiber γ)
  have hγs : hM.id γ * s ∈ D.fiber (α ⊓ γ) := by
    simpa only [inf_comm] using D.mul_mem_fiber (hM.id_mem_fiber γ) hs
  calc s * hM.id γ = (s * hM.id γ) * hM.id (α ⊓ γ) := (hM.mul_id_of_mem_fiber hsγ).symm
    _ = s * (hM.id γ * hM.id (α ⊓ γ)) := mul_assoc _ _ _
    _ = s * hM.id (α ⊓ γ) := by rw [hM.id_mul_id, inf_eq_right.mpr inf_le_right]
    _ = hM.id (α ⊓ γ) * s := mul_id_comm_of_le hM hs inf_le_left
    _ = (hM.id (α ⊓ γ) * hM.id γ) * s := by rw [hM.id_mul_id, inf_eq_left.mpr inf_le_right]
    _ = hM.id (α ⊓ γ) * (hM.id γ * s) := mul_assoc _ _ _
    _ = hM.id γ * s := hM.id_mul_of_mem_fiber hγs

/-- Monoid structure on each fiber `D.fiber α` with identity `hM.id α`. -/
@[expose, instance_reducible]
noncomputable def fiberMonoid (hM : D.IsMonoidDecomp) (α : Y) : Monoid (D.fiber α) where
  one := ⟨hM.id α, hM.id_mem_fiber α⟩
  one_mul a := Subtype.ext (hM.id_mul_of_mem_fiber a.property)
  mul_one a := Subtype.ext (hM.mul_id_of_mem_fiber a.property)

/-- Connecting homomorphism $\phi_{\alpha,\beta} : S_\alpha \to_{\mathrm{n}*} S_\beta$
($\beta \le \alpha$) sending $a_\alpha \mapsto a_\alpha e_\beta$. -/
@[expose] noncomputable def connectingMap (hM : D.IsMonoidDecomp) {α β : Y} (h : β ≤ α) :
    D.fiber α →ₙ* D.fiber β where
  toFun a := ⟨a.val * hM.id β, by
    simpa only [inf_eq_right.mpr h] using D.mul_mem_fiber a.property (hM.id_mem_fiber β)⟩
  map_mul' a b := Subtype.ext <| by
    calc (a.val * b.val) * hM.id β
        = (a.val * b.val) * (hM.id β * hM.id β) := by rw [(hM.id_isIdempotentElem β).eq]
      _ = a.val * (b.val * hM.id β) * hM.id β := by simp only [mul_assoc]
      _ = a.val * (hM.id β * b.val) * hM.id β := by rw [hM.mul_id_comm b.val β]
      _ = (a.val * hM.id β) * (b.val * hM.id β) := by simp only [mul_assoc]

@[simp, grind =] lemma connectingMap_apply_val (hM : D.IsMonoidDecomp) {α β : Y} (h : β ≤ α)
    (a : D.fiber α) : (hM.connectingMap h a : S) = (a : S) * hM.id β := rfl

/-- Each `connectingMap h` preserves fiber identities (hence is a monoid morphism). -/
theorem connectingMap_id (hM : D.IsMonoidDecomp) {α β : Y} (h : β ≤ α) :
    hM.connectingMap h ⟨hM.id α, hM.id_mem_fiber α⟩ = ⟨hM.id β, hM.id_mem_fiber β⟩ :=
  Subtype.ext (by simp only [connectingMap_apply_val, hM.id_mul_id, inf_eq_right.mpr h])

/-- The connecting map for $\alpha \le \alpha$ is the identity on `D.fiber α`. -/
theorem connectingMap_refl (hM : D.IsMonoidDecomp) (α : Y) (a : D.fiber α) :
    hM.connectingMap le_rfl a = a := Subtype.ext (hM.mul_id_of_mem_fiber a.property)

/-- Connecting maps compose functorially along $\gamma \le \beta \le \alpha$. -/
theorem connectingMap_comp (hM : D.IsMonoidDecomp) {α β γ : Y} (h₁ : β ≤ α) (h₂ : γ ≤ β)
    (a : D.fiber α) :
    hM.connectingMap h₂ (hM.connectingMap h₁ a) = hM.connectingMap (h₂.trans h₁) a :=
  Subtype.ext (by simp only [connectingMap_apply_val, mul_assoc, hM.id_mul_id, inf_eq_right.mpr h₂])

/-- The strong semilattice bundle formed by `D.fiber` and `hM.connectingMap`. -/
@[expose] noncomputable def strongBundle (hM : D.IsMonoidDecomp) :
    StrongSemilatticeBundle Y (fun α ↦ D.fiber α) where
  map _ _ h := hM.connectingMap h
  map_refl α a := hM.connectingMap_refl α a
  map_comp _ _ _ h₁ h₂ a := hM.connectingMap_comp h₁ h₂ a

@[simp, grind =] lemma strongBundle_map (hM : D.IsMonoidDecomp) {α β : Y} (h : β ≤ α) :
    hM.strongBundle.map h = hM.connectingMap h := rfl

private lemma strongSemilattice_ext_fiber (hM : D.IsMonoidDecomp) {α β : Y}
    {a : D.fiber α} {b : D.fiber β} (h : α = β) (hv : (a : S) = (b : S)) :
    (⟨α, a⟩ : StrongSemilattice hM.strongBundle) = ⟨β, b⟩ := by
  cases h; exact congrArg (StrongSemilattice.mk α) (Subtype.ext hv)

/-- **Automatic strongness**: a semigroup `S` with a monoid semilattice decomposition `D` over `Y`
is canonically isomorphic to `StrongSemilattice hM.strongBundle`. -/
@[expose] noncomputable def mulEquivStrongSemilattice (hM : D.IsMonoidDecomp) :
    S ≃* StrongSemilattice hM.strongBundle where
  toFun s := ⟨(D.toInf s).val, ⟨s, D.mem_fiber_self s⟩⟩
  invFun x := x.val.val
  left_inv _ := rfl
  right_inv := by rintro ⟨α, ⟨s, hs⟩⟩; exact strongSemilattice_ext_fiber hM hs rfl
  map_mul' a b := by
    have hidx : (D.toInf (a * b)).val = (D.toInf a).val ⊓ (D.toInf b).val := by
      rw [map_mul, InfSemigroup.mul_val]
    refine strongSemilattice_ext_fiber hM hidx ?_
    set γ : Y := (D.toInf a).val ⊓ (D.toInf b).val
    have hab : a * b ∈ D.fiber γ := D.mul_mem_fiber (D.mem_fiber_self a) (D.mem_fiber_self b)
    change a * b = (a * hM.id γ) * (b * hM.id γ)
    calc a * b = (a * b) * hM.id γ := (hM.mul_id_of_mem_fiber hab).symm
      _ = (a * b) * (hM.id γ * hM.id γ) := by rw [(hM.id_isIdempotentElem γ).eq]
      _ = a * (b * hM.id γ) * hM.id γ := by simp only [mul_assoc]
      _ = a * (hM.id γ * b) * hM.id γ := by rw [hM.mul_id_comm b γ]
      _ = (a * hM.id γ) * (b * hM.id γ) := by simp only [mul_assoc]

@[simp, grind =] lemma mulEquivStrongSemilattice_apply_idx (hM : D.IsMonoidDecomp) (s : S) :
    (hM.mulEquivStrongSemilattice s).idx = (D.toInf s).val := rfl

@[simp, grind =] lemma mulEquivStrongSemilattice_apply_val (hM : D.IsMonoidDecomp) (s : S) :
    ((hM.mulEquivStrongSemilattice s).val : S) = s := rfl

@[simp, grind =] lemma mulEquivStrongSemilattice_symm_apply (hM : D.IsMonoidDecomp)
    (x : StrongSemilattice hM.strongBundle) :
    hM.mulEquivStrongSemilattice.symm x = (x.val : S) := rfl

end IsMonoidDecomp
end MonoidDecomp
end SemilatticeDecomp

/-- Bridge from `IsSemilatticePartition`: if every fiber has a two-sided identity and these
identities are closed under multiplication, `SemilatticeDecomp.ofPartition hF` is a monoid
semilattice decomposition. -/
theorem IsSemilatticePartition.isMonoidDecomp_ofPartition {S Y : Type*} [Semigroup S]
    [SemilatticeInf Y] {F : Y → Subsemigroup S} (hF : IsSemilatticePartition F)
    (hid : ∀ α : Y, ∃ e ∈ F α, ∀ a ∈ F α, e * a = a ∧ a * e = a)
    (hmul : ∀ ⦃e₁ e₂ : S⦄,
      (∃ α : Y, e₁ ∈ F α ∧ ∀ a ∈ F α, e₁ * a = a ∧ a * e₁ = a) →
      (∃ β : Y, e₂ ∈ F β ∧ ∀ a ∈ F β, e₂ * a = a ∧ a * e₂ = a) →
      ∃ γ : Y, e₁ * e₂ ∈ F γ ∧ ∀ a ∈ F γ, (e₁ * e₂) * a = a ∧ a * (e₁ * e₂) = a) :
    (SemilatticeDecomp.ofPartition hF).IsMonoidDecomp := by
  rw [SemilatticeDecomp.isMonoidDecomp_iff_exists_mul]
  simpa only [SemilatticeDecomp.isFiberId_iff, SemilatticeDecomp.fiber_ofPartition] using
    ⟨hid, hmul⟩

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section NontrivialWitnesses

/-- Positive `[Nontrivial]` witness: constant strong semilattice over `Bool` with fiber
`Multiplicative ℤ` is nontrivial, full, a monoid decomposition, and a semilattice partition. -/
theorem exists_nontrivial_strongSemilattice_monoidDecomp :
    let B := StrongSemilatticeBundle.const Bool (Multiplicative ℤ)
    let D := StrongSemilattice.semilatticeDecomp B
    Nontrivial (StrongSemilattice B) ∧ D.IsFull ∧ D.IsMonoidDecomp ∧
      IsSemilatticePartition D.fiber := by
  let B := StrongSemilatticeBundle.const Bool (Multiplicative ℤ)
  let D := StrongSemilattice.semilatticeDecomp B
  have hId : ∀ α : Bool, D.IsFiberId α ⟨α, 1⟩ := fun α ↦ ⟨rfl, by
    rintro ⟨β, b⟩ hβ; cases (StrongSemilattice.mem_fiber_semilatticeDecomp_iff B).mp hβ
    simp only [StrongSemilattice.mk_mul_mk, one_mul, mul_one, and_self]⟩
  refine ⟨⟨⟨⟨false, 1⟩, ⟨true, 1⟩, fun h ↦ Bool.false_ne_true (congrArg StrongSemilattice.idx h)⟩⟩,
    (StrongSemilattice.isFull_semilatticeDecomp_iff B).mpr fun _ ↦ ⟨1⟩,
    ⟨fun α ↦ ⟨⟨α, 1⟩, hId α⟩, fun α β e₁ e₂ h₁ h₂ ↦ ?_⟩, D.isSemilatticePartition_fiber⟩
  have he₁ : e₁ = ⟨α, 1⟩ := ((hId α).2 e₁ h₁.1).1.symm.trans (h₁.2 ⟨α, 1⟩ rfl).2
  have he₂ : e₂ = ⟨β, 1⟩ := ((hId β).2 e₂ h₂.1).1.symm.trans (h₂.2 ⟨β, 1⟩ rfl).2
  subst he₁; subst he₂
  have hmul : (⟨α, 1⟩ : StrongSemilattice B) * ⟨β, 1⟩ = ⟨α ⊓ β, 1⟩ :=
    StrongSemilattice.ext rfl (heq_of_eq (mul_one (1 : Multiplicative ℤ)))
  simpa only [hmul] using hId (α ⊓ β)

/-- Positive `[Nontrivial]` inverse-semigroup witness on `Bool` with fiber
`InverseSemigroup.PartialPerm ℕ`: same-fiber `shift01`/`id0` satisfy $\mathcal{R}$ and fail
$\mathcal{L}$, while cross-fiber copies of `id0` fail $\mathcal{R}$. -/
private theorem strongSemilattice_partialPerm_green_witness :
    let B := StrongSemilatticeBundle.const Bool (InverseSemigroup.PartialPerm ℕ)
    GreenR (StrongSemilattice.of B true InverseSemigroup.PartialPerm.shift01)
      (StrongSemilattice.of B true InverseSemigroup.PartialPerm.id0) ∧
    ¬ GreenL (StrongSemilattice.of B true InverseSemigroup.PartialPerm.shift01)
      (StrongSemilattice.of B true InverseSemigroup.PartialPerm.id0) ∧
    ¬ GreenR (StrongSemilattice.of B false InverseSemigroup.PartialPerm.id0)
      (StrongSemilattice.of B true InverseSemigroup.PartialPerm.id0) := by
  let B := StrongSemilatticeBundle.const Bool (InverseSemigroup.PartialPerm ℕ)
  refine ⟨(StrongSemilattice.greenR_of_iff (B := B)).mpr greenR_and_not_greenL_shift01_id0.1,
    fun hL ↦ greenR_and_not_greenL_shift01_id0.2
      ((StrongSemilattice.greenL_of_iff (B := B)).mp hL),
    fun hR ↦ Bool.false_ne_true (StrongSemilattice.idx_eq_of_greenR hR)⟩

/-- Negative `[Nontrivial]` witness: constant decomposition of `Multiplicative ℤ` into
`InfSemigroup Bool` has empty `false`-fiber, failing `IsFull` and `IsMonoidDecomp`. -/
theorem exists_nontrivial_not_isFull_semilatticeDecomp :
    ∃ D : SemilatticeDecomp (Multiplicative ℤ) Bool, ¬ D.IsFull ∧ ¬ D.IsMonoidDecomp := by
  let D : SemilatticeDecomp (Multiplicative ℤ) Bool :=
    ⟨{ toFun := fun _ ↦ ⟨true⟩, map_mul' := fun _ _ ↦ rfl }⟩
  have hnf : ¬ D.IsFull := fun h ↦ by
    obtain ⟨_, hs⟩ := D.isFull_iff.mp h false; exact Bool.false_ne_true hs.symm
  exact ⟨D, hnf, fun hM ↦ hnf hM.isFull⟩

/-- Negative `[Nontrivial]` witness for `IsSemilatticePartition`: repeating `⊤` on `Bool`
violates disjointness. -/
theorem not_isSemilatticePartition_const_top :
    ¬ IsSemilatticePartition (fun _ : Bool ↦ (⊤ : Subsemigroup (Multiplicative ℤ))) := fun h ↦
  Set.disjoint_left.mp (h.disjoint Bool.false_ne_true) (Subsemigroup.mem_top 1)
    (Subsemigroup.mem_top 1)

/-- Sharpness witness for automatic strongness: on `Option ℤ` with `none` acting as an idempotent
annihilator, the `Bool`-decomposition is full and every fiber is a monoid, yet `{none, some 1}`
is not closed under multiplication so `IsMonoidDecomp` fails. -/
theorem exists_nontrivial_full_fiberIds_not_isMonoidDecomp :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S) (D : SemilatticeDecomp S Bool),
      D.IsFull ∧ (∀ α : Bool, ∃ e : S, D.IsFiberId α e) ∧ ¬ D.IsMonoidDecomp := by
  let mulOpt : Option ℤ → Option ℤ → Option ℤ
    | none, none => none
    | none, some _ => some 0
    | some _, none => some 0
    | some x, some y => some (x * y)
  let instS : Semigroup (Option ℤ) :=
    { mul := mulOpt
      mul_assoc := fun a b c ↦ by
        change mulOpt (mulOpt a b) c = mulOpt a (mulOpt b c)
        cases a <;> cases b <;> cases c
        all_goals first | rfl | exact congrArg some (by simp only [mul_zero, zero_mul, mul_assoc]) }
  let D : SemilatticeDecomp (Option ℤ) Bool :=
    ⟨{ toFun := fun x ↦ ⟨x.isNone⟩, map_mul' := fun a b ↦ by cases a <;> cases b <;> rfl }⟩
  have hId_true : D.IsFiberId true none :=
    ⟨rfl, fun a ha ↦ by cases a <;> [exact ⟨rfl, rfl⟩; exact False.elim (Bool.false_ne_true ha)]⟩
  have hId_false : D.IsFiberId false (some 1) :=
    ⟨rfl, fun a ha ↦ by
      cases a with
      | none => exact False.elim (Bool.false_ne_true ha.symm)
      | some z =>
        change mulOpt (some 1) (some z) = some z ∧ mulOpt (some z) (some 1) = some z
        simp only [mulOpt, one_mul, mul_one, and_self]⟩
  have hIds : ∀ α : Bool, ∃ e : Option ℤ, D.IsFiberId α e := fun α ↦
    Bool.casesOn α ⟨some 1, hId_false⟩ ⟨none, hId_true⟩
  have hFull : D.IsFull := D.isFull_iff.mpr fun α ↦ let ⟨e, he⟩ := hIds α; ⟨e, he.1⟩
  have hNotM : ¬ D.IsMonoidDecomp := fun hM ↦ by
    have h1 := ((hM.2 hId_true hId_false).2 (some 1) rfl).1
    change mulOpt (mulOpt none (some 1)) (some 1) = some 1 at h1
    simp only [mulOpt, zero_mul, Option.some.injEq] at h1
    exact zero_ne_one h1
  exact ⟨Option ℤ, instS, inferInstance, D, hFull, hIds, hNotM⟩

end NontrivialWitnesses

end Semigroup
