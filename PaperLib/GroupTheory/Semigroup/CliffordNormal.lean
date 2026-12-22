module

public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import PaperLib.GroupTheory.Semigroup.InverseQuotient
public import PaperLib.GroupTheory.Semigroup.Stability
public import Mathlib.Algebra.Group.Subsemigroup.Operations

/-!
# Clifford Semigroup Morphisms, Normal Subsets, Congruences, and Additive Inverse Semigroups

Morphism theory, normal subsets, idempotent-separating congruences, and additive duality for
inverse and Clifford semigroups:
1. Associated idempotent `InverseSemigroup.idem` ($e_a = a a^*$), Clifford idempotent calculus, and
   Howie's homomorphic-image theorem on `f.srange` (`rangeInverseSemigroup`, `srange`).
2. Morphisms of strong semilattices of groups (`Semigroup.StrongSemilattice.GroupHom`) and
   Petrich's equivalence `Semigroup.StrongSemilattice.groupHomEquivMulHom`.
3. Normal subsets (`InverseSemigroup.IsNormalSubset`, `InverseSemigroup.CliffordNormalSubset`),
   group and fiber order isomorphisms, and idempotent-separating quotient congruences
   (`Con.IsIdempotentSeparating`, `InverseSemigroup.normalCon`, `normalConIdempotentOrderIso`).
4. Root-level `AddInverseSemigroup`, `AddGroup` and `Multiplicative` / `Additive` instances,
   `AddInverseSemigroup.idem`, `AddInverseSemigroup.eq_neg_of_addInverse`,
   `IsAddCliffordSemigroup`, `isAddCliffordSemigroup_iff_add_neg_eq_neg_add`, `IsNormalSubset`,
   and `map_neg`.

## Main declarations

- `InverseSemigroup.idem`, `InverseSemigroup.rangeInverseSemigroup`,
  `Semigroup.IsCliffordSemigroup.srange`, `InverseSemigroup.coe_star_srange`,
  `InverseSemigroup.coe_idem_srange`.
- `Semigroup.StrongSemilattice.GroupHom`, `Semigroup.StrongSemilattice.GroupHom.toMulHom`,
  `Semigroup.StrongSemilattice.GroupHom.ofMulHom`,
  `Semigroup.StrongSemilattice.groupHomEquivMulHom`.
- `Con.IsIdempotentSeparating`, `InverseSemigroup.IsNormalSubset`,
  `InverseSemigroup.CliffordNormalSubset`, `InverseSemigroup.cliffordNormalSubsetGroupOrderIso`,
  `Semigroup.StrongSemilatticeBundle.IsInvariantNormalFamily`,
  `InverseSemigroup.cliffordNormalSubsetStrongSemilatticeOrderIso`, `InverseSemigroup.normalCon`,
  `InverseSemigroup.normalConIdempotentOrderIso`.
- `AddInverseSemigroup`, `instAddInverseSemigroupOfAddGroup`,
  `instInverseSemigroupMultiplicative`, `instAddInverseSemigroupAdditive`,
  `AddInverseSemigroup.idempotents`, `AddInverseSemigroup.idem`,
  `AddInverseSemigroup.eq_neg_of_addInverse`, `AddInverseSemigroup.IsAddCliffordSemigroup`,
  `AddInverseSemigroup.isAddCliffordSemigroup_iff_add_neg_eq_neg_add`,
  `AddInverseSemigroup.IsNormalSubset`, `AddInverseSemigroup.map_neg`.

## References

* Francesco Catino, Marzia Mazzotta, Paola Stefanelli, *Rota-Baxter operators on Clifford
  semigroups and the Yang-Baxter equation*, arXiv:2204.05004 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace InverseSemigroup
section Idem
variable {S : Type*} [InverseSemigroup S]
/-- Associated right idempotent $e_a = a a^* \in E(S)$ of $a \in S$. -/
@[expose] def idem (a : S) : S := a * star a

/-- Definitional unfolding of `InverseSemigroup.idem`. -/
lemma idem_def (a : S) : idem a = a * star a := rfl

/-- For every $a \in S$, `idem a` belongs to `idempotents S`. -/
theorem idem_mem_idempotents (a : S) : idem a ∈ idempotents S := mul_star_self_mem_idempotents a

@[simp, grind =] theorem idem_mul_idem (a : S) : idem a * idem a = idem a :=
  mem_idempotents_iff.mp (idem_mem_idempotents a)

@[simp, grind =] theorem star_idem (a : S) : star (idem a) = idem a :=
  star_eq_self_of_mem_idempotents (idem_mem_idempotents a)

/-- Applying `idem` is idempotent: $e_{e_a} = e_a$. -/
@[simp, grind =] theorem idem_idem (a : S) : idem (idem a) = idem a := by
  rw [idem_def, star_idem, idem_mul_idem]

/-- Left multiplication by `idem a` fixes $a$: $(a a^*) a = a$. -/
@[simp, grind =] theorem idem_mul_self (a : S) : idem a * a = a := mul_star_mul_self a

/-- On idempotents $e \in E(S)$, `idem e = e`. -/
theorem idem_eq_self_of_mem_idempotents {e : S} (he : e ∈ idempotents S) : idem e = e := by
  rw [idem_def, star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he]

/-- Any semigroup homomorphism between inverse semigroups preserves `idem`. -/
theorem map_idem {T : Type*} [InverseSemigroup T] (f : S →ₙ* T) (a : S) :
    f (idem a) = idem (f a) := by rw [idem_def, idem_def, map_mul, map_star]
end Idem
end InverseSemigroup
namespace Semigroup
section CliffordIdemCalculus
open _root_.InverseSemigroup
variable {S : Type*} [InverseSemigroup S]
/-- In a Clifford semigroup, $e_a = a^* a$ for every $a \in S$. -/
theorem IsCliffordSemigroup.idem_eq_star_mul (hC : IsCliffordSemigroup S) (a : S) :
    idem a = star a * a := hC.mul_star_eq_star_mul a

/-- In a Clifford semigroup, right multiplication by `idem a` fixes $a$: $a e_a = a$. -/
theorem IsCliffordSemigroup.mul_idem_self (hC : IsCliffordSemigroup S) (a : S) :
    a * idem a = a := by
  rw [hC.idem_eq_star_mul a, ← mul_assoc, InverseSemigroup.mul_star_mul_self]

/-- In a Clifford semigroup, `idem (star a) = idem a`. -/
theorem IsCliffordSemigroup.idem_star (hC : IsCliffordSemigroup S) (a : S) :
    idem (star a) = idem a := by rw [idem_def, star_star, ← hC.idem_eq_star_mul a]

/-- In a Clifford semigroup, every element `idem a` commutes with all elements of $S$. -/
theorem IsCliffordSemigroup.idem_comm (hC : IsCliffordSemigroup S) (a b : S) :
    idem a * b = b * idem a := hC (idem a) (idem_mem_idempotents a) b

/-- In a Clifford semigroup, `idem` is multiplicative: $e_{a b} = e_a e_b$. -/
theorem IsCliffordSemigroup.idem_mul (hC : IsCliffordSemigroup S) (a b : S) :
    idem (a * b) = idem a * idem b := hC.mul_star_mul a b

/-- In a Clifford semigroup, conjugating $a b$ by $a$ recovers $b a$: $a^* (a b) a = b a$. -/
theorem IsCliffordSemigroup.star_mul_mul_self (hC : IsCliffordSemigroup S) (a b : S) :
    star a * (a * b) * a = b * a := by
  calc star a * (a * b) * a = (star a * a) * (b * a) := by simp only [mul_assoc]
    _ = idem a * (idem (b * a) * (b * a)) := by
      rw [← hC.idem_eq_star_mul a, idem_mul_self (b * a)]
    _ = (idem a * (idem b * idem a)) * (b * a) := by rw [hC.idem_mul b a, ← mul_assoc (idem a)]
    _ = (idem a * (idem a * idem b)) * (b * a) := by
      rw [InverseSemigroup.comm_of_idempotent (idem_mem_idempotents b) (idem_mem_idempotents a)]
    _ = (idem b * idem a) * (b * a) := by
      rw [← mul_assoc (idem a), idem_mul_idem,
        InverseSemigroup.comm_of_idempotent (idem_mem_idempotents a) (idem_mem_idempotents b)]
    _ = b * a := by rw [← hC.idem_mul b a, idem_mul_self]

/-- In a Clifford semigroup, if $a b$ is idempotent, then $b a = a b$. -/
theorem IsCliffordSemigroup.comm_of_mul_mem_idempotents (hC : IsCliffordSemigroup S) {a b : S}
    (hab : a * b ∈ idempotents S) : b * a = a * b := by
  rw [← hC.star_mul_mul_self a b, mul_assoc (star a), hC (a * b) hab a, ← mul_assoc,
    ← hC.idem_eq_star_mul a, ← idem_eq_self_of_mem_idempotents hab, hC.idem_mul a b,
    ← mul_assoc, idem_mul_idem]
end CliffordIdemCalculus
end Semigroup
namespace InverseSemigroup
section HomomorphicImages
open _root_.Semigroup
variable {S T : Type*} [InverseSemigroup S] [Semigroup T]
/-- Every homomorphism $f : S \to_{\mathrm{n}*} T$ sends $(a, a^*)$ to semigroup inverses in $T$. -/
theorem isSemigroupInverse_map_star (f : S →ₙ* T) (a : S) :
    IsSemigroupInverse (f a) (f (star a)) := (isSemigroupInverse_star a).map f

/-- For $f : S \to_{\mathrm{n}*} T$ out of a Clifford semigroup, $f(a)$ and $f(a^*)$ commute. -/
theorem _root_.Semigroup.IsCliffordSemigroup.map_mul_map_star_comm (hC : IsCliffordSemigroup S)
    (f : S →ₙ* T) (a : S) : f a * f (star a) = f (star a) * f a := by
  rw [← map_mul, ← map_mul, hC.mul_star_eq_star_mul a]

/-- Every idempotent in `Set.range f` commutes with every element of `Set.range f`. -/
theorem _root_.Semigroup.IsCliffordSemigroup.comm_of_mem_range_of_isIdempotentElem
    (hC : IsCliffordSemigroup S) (f : S →ₙ* T) {e y : T} (he_mem : e ∈ Set.range f)
    (he : IsIdempotentElem e) (hy : y ∈ Set.range f) : e * y = y * e := by
  rcases he_mem with ⟨u, rfl⟩; rcases hy with ⟨b, rfl⟩
  have hu_idem : f (idem u) = f u := by
    calc f (idem u) = (f u * f u) * f (star u) := by rw [idem_def, map_mul, he.eq]
      _ = f (u * (star u * u)) := by rw [mul_assoc, ← map_mul, ← map_mul, hC.mul_star_eq_star_mul u]
      _ = f u := by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self]
  rw [← hu_idem, ← map_mul, ← map_mul, hC.idem_comm u b]

/-- The range subsemigroup `f.srange` out of a Clifford semigroup has unique semigroup inverses. -/
theorem _root_.Semigroup.IsCliffordSemigroup.hasUniqueInverses_srange (hC : IsCliffordSemigroup S)
    (f : S →ₙ* T) : HasUniqueInverses f.srange := by
  refine hasUniqueInverses_iff_isRegular_and_comm.mpr ⟨?_, fun e₁ e₂ he₁ _ ↦
    Subtype.ext (hC.comm_of_mem_range_of_isIdempotentElem f e₁.property
        (congrArg Subtype.val he₁) e₂.property)⟩
  rintro ⟨_, ⟨a, rfl⟩⟩
  rcases isSemigroupInverse_iff.mp (isSemigroupInverse_map_star f a) with ⟨h1, h2⟩
  exact isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mpr
    ⟨⟨f (star a), ⟨star a, rfl⟩⟩, isSemigroupInverse_iff.mpr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩

/-- Canonical `InverseSemigroup` structure on `f.srange` out of a Clifford semigroup $S$. -/
@[expose, instance_reducible] noncomputable def rangeInverseSemigroup
    (hC : IsCliffordSemigroup S) (f : S →ₙ* T) : InverseSemigroup f.srange :=
  HasUniqueInverses.toInverseSemigroup (hC.hasUniqueInverses_srange f)

/-- The range subsemigroup `f.srange` out of a Clifford semigroup is itself Clifford. -/
theorem _root_.Semigroup.IsCliffordSemigroup.srange (hC : IsCliffordSemigroup S) (f : S →ₙ* T) :
    @IsCliffordSemigroup f.srange (rangeInverseSemigroup hC f) := by
  let _ : InverseSemigroup f.srange := rangeInverseSemigroup hC f
  exact fun e he x ↦ Subtype.ext <|
    hC.comm_of_mem_range_of_isIdempotentElem f e.property (congrArg Subtype.val he) x.property

/-- Under `rangeInverseSemigroup hC f`, the involution of $f(a) \in f(S)$ equals $f(a^*)$. -/
theorem coe_star_srange (hC : IsCliffordSemigroup S) (f : S →ₙ* T) (a : S) :
    ((@star f.srange (rangeInverseSemigroup hC f).toStar ⟨f a, ⟨a, rfl⟩⟩ : f.srange) : T) =
      f (star a) := by
  let _ : InverseSemigroup f.srange := rangeInverseSemigroup hC f
  exact congrArg Subtype.val (map_star f.srangeRestrict a).symm

/-- Under `rangeInverseSemigroup hC f`, `idem` of $f(a) \in f(S)$ equals $f(\mathrm{idem}\, a)$. -/
theorem coe_idem_srange (hC : IsCliffordSemigroup S) (f : S →ₙ* T) (a : S) :
    ((@idem f.srange (rangeInverseSemigroup hC f) ⟨f a, ⟨a, rfl⟩⟩ : f.srange) : T) =
      f (idem a) := by
  let _ : InverseSemigroup f.srange := rangeInverseSemigroup hC f
  exact congrArg Subtype.val (map_idem f.srangeRestrict a).symm
end HomomorphicImages
end InverseSemigroup
namespace Semigroup
section StrongSemilatticeGroupMorphisms
private lemma mulHom_group_map_one {G₁ G₂ : Type*} [Group G₁] [Group G₂] (φ : G₁ →ₙ* G₂) :
    φ 1 = 1 := mul_left_cancel ((φ.map_mul 1 1).symm.trans (by rw [mul_one, mul_one]))

private lemma mulHom_group_map_inv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (φ : G₁ →ₙ* G₂)
    (g : G₁) : φ g⁻¹ = (φ g)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← φ.map_mul, inv_mul_cancel, mulHom_group_map_one]

/-- Every connecting homomorphism in a strong semilattice bundle of groups preserves $1$. -/
@[grind =] theorem StrongSemilatticeBundle.map_one_of_group {Y : Type*} [SemilatticeInf Y]
    {G : Y → Type*} [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G)
    {α β : Y} (hle : β ≤ α) : B.map hle 1 = 1 := mulHom_group_map_one (B.map hle)

/-- Every connecting homomorphism in a strong semilattice bundle of groups preserves inverses. -/
@[grind =] theorem StrongSemilatticeBundle.map_inv_of_group {Y : Type*} [SemilatticeInf Y]
    {G : Y → Type*} [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G)
    {α β : Y} (hle : β ≤ α) (x : G α) : B.map hle x⁻¹ = (B.map hle x)⁻¹ :=
  mulHom_group_map_inv (B.map hle) x
namespace StrongSemilattice
private lemma groupMul_heq {Y' : Type*} {G' : Y' → Type*} [∀ α', Group (G' α')]
    {β γ : Y'} (h : β = γ) {a₁ a₂ : G' β} {b₁ b₂ : G' γ}
    (h₁ : HEq a₁ b₁) (h₂ : HEq a₂ b₂) : HEq (a₁ * a₂) (b₁ * b₂) := by
  subst h; cases h₁; cases h₂; rfl

private lemma groupAsInverse_heq {Y' : Type*} {G' : Y' → Type*} {α' β' : Y'} (h : α' = β')
    {x : G' α'} {y : G' β'} (hv : HEq x y) :
    HEq (⟨x⟩ : GroupAsInverseSemigroup (G' α')) (⟨y⟩ : GroupAsInverseSemigroup (G' β')) := by
  subst h; cases hv; rfl
section GroupHomDefs
variable {Y Y' Y'' Y''' : Type*} [SemilatticeInf Y] [SemilatticeInf Y']
  [SemilatticeInf Y''] [SemilatticeInf Y''']
variable {G : Y → Type*} {G' : Y' → Type*} {G'' : Y'' → Type*} {G''' : Y''' → Type*}
  [∀ α, Group (G α)] [∀ α', Group (G' α')] [∀ α'', Group (G'' α'')] [∀ α''', Group (G''' α''')]
/-- Bundled morphism between strong semilattices of groups `B` and `B'`. -/
@[ext]
structure GroupHom (B : StrongSemilatticeBundle Y G) (B' : StrongSemilatticeBundle Y' G') where
  /-- Underlying meet-semilattice homomorphism on indices. -/
  idxHom : InfHom Y Y'
  /-- Family of fiberwise group homomorphisms $G_\alpha \to^* G'_{\eta(\alpha)}$. -/
  fiberHom : ∀ α : Y, G α →* G' (idxHom α)
  /-- Compatibility of fiber homomorphisms with bundle connecting maps. -/
  comm : ∀ ⦃α β : Y⦄ (hle : β ≤ α) (x : G α),
    fiberHom β (B.map hle x) = B'.map (OrderHomClass.mono idxHom hle) (fiberHom α x)
namespace GroupHom
variable {B : StrongSemilatticeBundle Y G} {B' : StrongSemilatticeBundle Y' G'}
  {B'' : StrongSemilatticeBundle Y'' G''} {B''' : StrongSemilatticeBundle Y''' G'''}
/-- Identity morphism on a strong semilattice bundle of groups `B`. -/
@[expose] protected def id (B : StrongSemilatticeBundle Y G) : GroupHom B B :=
  ⟨InfHom.id Y, fun α ↦ MonoidHom.id (G α), fun _ _ _ _ ↦ rfl⟩

@[simp, grind =] lemma id_idxHom (B : StrongSemilatticeBundle Y G) :
    (GroupHom.id B).idxHom = InfHom.id Y := rfl

@[simp, grind =] lemma id_fiberHom (B : StrongSemilatticeBundle Y G) (α : Y) :
    (GroupHom.id B).fiberHom α = MonoidHom.id (G α) := rfl

/-- Composition of morphisms of strong semilattices of groups. -/
@[expose] def comp (ψ : GroupHom B' B'') (φ : GroupHom B B') : GroupHom B B'' where
  idxHom := ψ.idxHom.comp φ.idxHom
  fiberHom α := (ψ.fiberHom (φ.idxHom α)).comp (φ.fiberHom α)
  comm {α β} hle x := by
    change ψ.fiberHom (φ.idxHom β) (φ.fiberHom β (B.map hle x)) = _
    rw [φ.comm hle x, ψ.comm (OrderHomClass.mono φ.idxHom hle) (φ.fiberHom α x)]; rfl

@[simp, grind =] lemma comp_idxHom (ψ : GroupHom B' B'') (φ : GroupHom B B') :
    (ψ.comp φ).idxHom = ψ.idxHom.comp φ.idxHom := rfl

@[grind =] lemma comp_fiberHom_apply (ψ : GroupHom B' B'') (φ : GroupHom B B')
    (α : Y) (x : G α) : (ψ.comp φ).fiberHom α x = ψ.fiberHom (φ.idxHom α) (φ.fiberHom α x) := rfl

@[simp, grind =] lemma comp_id (φ : GroupHom B B') : φ.comp (GroupHom.id B) = φ := by ext <;> rfl

@[simp, grind =] lemma id_comp (φ : GroupHom B B') : (GroupHom.id B').comp φ = φ := by ext <;> rfl

@[simp, grind =] lemma comp_assoc (χ : GroupHom B'' B''') (ψ : GroupHom B' B'')
    (φ : GroupHom B B') : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext <;> rfl

private lemma groupMap_heq {δ β γ : Y'} (h₁ : β ≤ δ) (h₂ : γ ≤ δ) (h : β = γ) (x : G' δ) :
    HEq (B'.map h₁ x) (B'.map h₂ x) := by subst h; rfl

/-- Semigroup homomorphism induced by a `GroupHom` between strong semilattices of groups. -/
@[expose] def toMulHom (φ : GroupHom B B') :
    StrongSemilattice B.toGroupInverse →ₙ* StrongSemilattice B'.toGroupInverse where
  toFun p := ⟨φ.idxHom p.idx, ⟨φ.fiberHom p.idx p.val.val⟩⟩
  map_mul' p q := by
    rcases p with ⟨α, ⟨a⟩⟩; rcases q with ⟨β, ⟨b⟩⟩
    have hidx : φ.idxHom (α ⊓ β) = φ.idxHom α ⊓ φ.idxHom β := map_inf φ.idxHom α β
    refine StrongSemilattice.ext hidx (groupAsInverse_heq hidx ?_)
    change HEq (φ.fiberHom (α ⊓ β) (B.map inf_le_left a * B.map inf_le_right b))
      (B'.map inf_le_left (φ.fiberHom α a) * B'.map inf_le_right (φ.fiberHom β b))
    rw [map_mul, φ.comm inf_le_left a, φ.comm inf_le_right b]
    exact groupMul_heq hidx
      (groupMap_heq (OrderHomClass.mono φ.idxHom inf_le_left) inf_le_left hidx (φ.fiberHom α a))
      (groupMap_heq (OrderHomClass.mono φ.idxHom inf_le_right) inf_le_right hidx (φ.fiberHom β b))

@[simp, grind =] lemma toMulHom_apply (φ : GroupHom B B') (α : Y) (x : G α) :
    φ.toMulHom ⟨α, ⟨x⟩⟩ = ⟨φ.idxHom α, ⟨φ.fiberHom α x⟩⟩ := rfl

@[simp, grind =] lemma toMulHom_idx (φ : GroupHom B B')
    (p : StrongSemilattice B.toGroupInverse) : (φ.toMulHom p).idx = φ.idxHom p.idx := rfl

private lemma mk_cast_val {p : StrongSemilattice B'.toGroupInverse} {γ : Y'} (hp : p.idx = γ) :
    p = ⟨γ, ⟨(hp ▸ p.val).val⟩⟩ := by rcases p with ⟨δ, ⟨_⟩⟩; dsimp only at hp; subst hp; rfl
section OfMulHomSection
variable (f : StrongSemilattice B.toGroupInverse →ₙ* StrongSemilattice B'.toGroupInverse)
/-- Any homomorphism between strong semilattices of groups maps each fiber into a single fiber. -/
theorem map_idx_eq_idx_one (α : Y) (x : G α) : (f ⟨α, ⟨x⟩⟩).idx = (f ⟨α, ⟨1⟩⟩).idx :=
  idx_eq_of_greenR
    ((greenR_of_iff.mpr (Group.greenH (⟨x⟩ : GroupAsInverseSemigroup (G α)) ⟨1⟩).greenR).map f)

private lemma ofMulHom_mk_eq (α : Y) (x : G α) :
    f ⟨α, ⟨x⟩⟩ = ⟨(f ⟨α, ⟨1⟩⟩).idx, ⟨(map_idx_eq_idx_one f α x ▸ (f ⟨α, ⟨x⟩⟩).val).val⟩⟩ :=
  mk_cast_val (map_idx_eq_idx_one f α x)

/-- Fiber group homomorphism $G_\alpha \to^* G'_{(f \langle\alpha, 1\rangle).\mathrm{idx}}$
extracted from $f$. -/
@[expose] def ofMulHomFiberHom (α : Y) : G α →* G' (f ⟨α, ⟨1⟩⟩).idx :=
  MonoidHom.mk' (fun x ↦ (map_idx_eq_idx_one f α x ▸ (f ⟨α, ⟨x⟩⟩).val).val) fun x y ↦ by
    have hL : f (⟨α, ⟨x⟩⟩ * ⟨α, ⟨y⟩⟩) = ⟨(f ⟨α, ⟨1⟩⟩).idx,
        ⟨(map_idx_eq_idx_one f α (x * y) ▸ (f ⟨α, ⟨x * y⟩⟩).val).val⟩⟩ := by
      rw [mk_mul_mk]; exact ofMulHom_mk_eq f α (x * y)
    have hR : f ⟨α, ⟨x⟩⟩ * f ⟨α, ⟨y⟩⟩ = ⟨(f ⟨α, ⟨1⟩⟩).idx,
        ⟨(map_idx_eq_idx_one f α x ▸ (f ⟨α, ⟨x⟩⟩).val).val *
          (map_idx_eq_idx_one f α y ▸ (f ⟨α, ⟨y⟩⟩).val).val⟩⟩ := by
      conv_lhs => rw [ofMulHom_mk_eq f α x, ofMulHom_mk_eq f α y]
      exact mk_mul_mk (B := B'.toGroupInverse) _ _
    exact congrArg GroupAsInverseSemigroup.val
      ((StrongSemilattice.mk_inj_iff (B := B'.toGroupInverse)).mp
        ((hL.symm.trans (map_mul f _ _)).trans hR))

/-- Reconstruct a bundled `GroupHom B B'` from any semigroup homomorphism. -/
@[expose] def ofMulHom : GroupHom B B' where
  idxHom := { toFun := fun α ↦ (f ⟨α, ⟨1⟩⟩).idx
              map_inf' := fun α β ↦ by
                have hmul : (⟨α, ⟨1⟩⟩ : StrongSemilattice B.toGroupInverse) * ⟨β, ⟨1⟩⟩ =
                    ⟨α ⊓ β, ⟨1⟩⟩ := StrongSemilattice.ext rfl (by
                  change HEq (⟨B.map inf_le_left 1 * B.map inf_le_right 1⟩ :
                      GroupAsInverseSemigroup (G (α ⊓ β)))
                    (⟨1⟩ : GroupAsInverseSemigroup (G (α ⊓ β)))
                  rw [B.map_one_of_group, B.map_one_of_group, mul_one])
                simp only [← hmul, map_mul, mul_idx] }
  fiberHom := ofMulHomFiberHom f
  comm {α β} hle x := by
    have hle' : (f ⟨β, ⟨1⟩⟩).idx ≤ (f ⟨α, ⟨1⟩⟩).idx := by
      have hmul : (⟨α, ⟨1⟩⟩ : StrongSemilattice B.toGroupInverse) * ⟨β, ⟨1⟩⟩ = ⟨β, ⟨1⟩⟩ := by
        rw [mul_of_le hle]
        exact congrArg (StrongSemilattice.mk β) (GroupAsInverseSemigroup.ext (by
          change B.map hle 1 * 1 = 1; rw [B.map_one_of_group, mul_one]))
      have hidx := congrArg idx (map_mul f ⟨α, ⟨1⟩⟩ ⟨β, ⟨1⟩⟩)
      rw [hmul, mul_idx] at hidx; exact inf_eq_right.mp hidx.symm
    have hprod : (⟨α, ⟨x⟩⟩ : StrongSemilattice B.toGroupInverse) * ⟨β, ⟨1⟩⟩ =
        ⟨β, ⟨B.map hle x⟩⟩ := by
      rw [mul_of_le hle]
      exact congrArg (StrongSemilattice.mk β) (GroupAsInverseSemigroup.ext (mul_one (B.map hle x)))
    have hfL : f (⟨α, ⟨x⟩⟩ * ⟨β, ⟨1⟩⟩) =
        ⟨(f ⟨β, ⟨1⟩⟩).idx, ⟨ofMulHomFiberHom f β (B.map hle x)⟩⟩ :=
      (congrArg f hprod).trans (ofMulHom_mk_eq f β (B.map hle x))
    have hfR : f ⟨α, ⟨x⟩⟩ * f ⟨β, ⟨1⟩⟩ =
        ⟨(f ⟨β, ⟨1⟩⟩).idx, ⟨B'.map hle' (ofMulHomFiberHom f α x) * 1⟩⟩ := by
      conv_lhs => rw [ofMulHom_mk_eq f α x, ofMulHom_mk_eq f β 1]
      change (⟨(f ⟨α, ⟨1⟩⟩).idx, ⟨ofMulHomFiberHom f α x⟩⟩ :
          StrongSemilattice B'.toGroupInverse) * ⟨(f ⟨β, ⟨1⟩⟩).idx, ⟨ofMulHomFiberHom f β 1⟩⟩ = _
      rw [(ofMulHomFiberHom f β).map_one, mul_of_le (B := B'.toGroupInverse) hle']; rfl
    exact (congrArg GroupAsInverseSemigroup.val
      ((StrongSemilattice.mk_inj_iff (B := B'.toGroupInverse)).mp
        ((hfL.symm.trans (map_mul f ⟨α, ⟨x⟩⟩ ⟨β, ⟨1⟩⟩)).trans hfR))).trans (mul_one _)

@[simp, grind =] lemma ofMulHom_idxHom_apply (α : Y) : (ofMulHom f).idxHom α = (f ⟨α, ⟨1⟩⟩).idx :=
  rfl

@[simp] lemma toMulHom_ofMulHom : (ofMulHom f).toMulHom = f :=
  MulHom.ext fun ⟨α, ⟨x⟩⟩ ↦ (ofMulHom_mk_eq f α x).symm
end OfMulHomSection
@[simp] lemma ofMulHom_toMulHom (φ : GroupHom B B') : ofMulHom φ.toMulHom = φ := by
  refine GroupHom.ext (by ext α; rfl) (heq_of_eq (funext fun α ↦ MonoidHom.ext fun x ↦ ?_))
  have h : (⟨φ.idxHom α, ⟨φ.fiberHom α x⟩⟩ : StrongSemilattice B'.toGroupInverse) =
      ⟨φ.idxHom α, ⟨(ofMulHom φ.toMulHom).fiberHom α x⟩⟩ := ofMulHom_mk_eq φ.toMulHom α x
  exact (congrArg GroupAsInverseSemigroup.val
    ((StrongSemilattice.mk_inj_iff (B := B'.toGroupInverse)).mp h)).symm
end GroupHom

/-- **Petrich's morphism correspondence**: bundled morphisms `GroupHom B B'` are in canonical
bijection with semigroup homomorphisms between the associated strong semilattices of groups. -/
@[expose] def groupHomEquivMulHom (B : StrongSemilatticeBundle Y G)
    (B' : StrongSemilatticeBundle Y' G') :
    GroupHom B B' ≃
      (StrongSemilattice B.toGroupInverse →ₙ* StrongSemilattice B'.toGroupInverse) :=
  ⟨GroupHom.toMulHom, GroupHom.ofMulHom, GroupHom.ofMulHom_toMulHom, GroupHom.toMulHom_ofMulHom⟩

@[simp, grind =] lemma groupHomEquivMulHom_apply (B : StrongSemilatticeBundle Y G)
    (B' : StrongSemilatticeBundle Y' G') (φ : GroupHom B B') :
    groupHomEquivMulHom B B' φ = φ.toMulHom := rfl

@[simp, grind =] lemma groupHomEquivMulHom_symm_apply (B : StrongSemilatticeBundle Y G)
    (B' : StrongSemilatticeBundle Y' G')
    (f : StrongSemilattice B.toGroupInverse →ₙ* StrongSemilattice B'.toGroupInverse) :
    (groupHomEquivMulHom B B').symm f = GroupHom.ofMulHom f := rfl
end GroupHomDefs
end StrongSemilattice
end StrongSemilatticeGroupMorphisms
end Semigroup

namespace Con
/-- A multiplicative congruence $c$ on a magma $S$ is *idempotent-separating* if distinct
idempotents of $S$ lie in distinct congruence classes of $c$. -/
@[expose] def IsIdempotentSeparating {S : Type*} [Mul S] (c : Con S) : Prop :=
  ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → c e f → e = f

/-- Definitional unfolding of `Con.IsIdempotentSeparating`. -/
lemma isIdempotentSeparating_def {S : Type*} [Mul S] (c : Con S) : c.IsIdempotentSeparating =
    ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → c e f → e = f := rfl

@[simp, grind =] lemma isIdempotentSeparating_iff {S : Type*} [Mul S] {c : Con S} :
    c.IsIdempotentSeparating ↔
      ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → c e f → e = f := Iff.rfl
end Con

namespace Semigroup
/-- Every quotient of a Clifford semigroup by a multiplicative congruence is Clifford. -/
theorem IsCliffordSemigroup.quotient {S : Type*} [InverseSemigroup S]
    (hC : IsCliffordSemigroup S) (c : Con S) : IsCliffordSemigroup c.Quotient :=
  ((isCliffordSemigroup_tfae c.Quotient).out 1 2 :
    IsCliffordSemigroup c.Quotient ↔ ∀ q : c.Quotient, q * star q = star q * q).mpr fun q ↦
    Con.induction_on q fun x ↦ by
      rw [Con.coe_star, ← Con.coe_mul, ← Con.coe_mul, hC.mul_star_eq_star_mul x]

/-- A family of fiber subgroups $K_\alpha \le G_\alpha$ over `B` is an *invariant normal family* if
each $K_\alpha \trianglelefteq G_\alpha$ and connecting maps preserve membership. -/
@[expose] def StrongSemilatticeBundle.IsInvariantNormalFamily {Y : Type*} [SemilatticeInf Y]
    {G : Y → Type*} [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G)
    (K : ∀ α : Y, Subgroup (G α)) : Prop :=
  (∀ α : Y, (K α).Normal) ∧ ∀ ⦃α β : Y⦄ (hle : β ≤ α) ⦃x : G α⦄, x ∈ K α → B.map hle x ∈ K β

/-- Definitional unfolding of `StrongSemilatticeBundle.IsInvariantNormalFamily`. -/
lemma StrongSemilatticeBundle.isInvariantNormalFamily_def {Y : Type*} [SemilatticeInf Y]
    {G : Y → Type*} [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G)
    (K : ∀ α : Y, Subgroup (G α)) : B.IsInvariantNormalFamily K =
      ((∀ α : Y, (K α).Normal) ∧
        ∀ ⦃α β : Y⦄ (hle : β ≤ α) ⦃x : G α⦄, x ∈ K α → B.map hle x ∈ K β) := rfl

@[simp, grind =] theorem StrongSemilatticeBundle.isInvariantNormalFamily_iff
    {Y : Type*} [SemilatticeInf Y] {G : Y → Type*} [∀ α, Group (G α)]
    {B : StrongSemilatticeBundle Y G} {K : ∀ α : Y, Subgroup (G α)} :
    B.IsInvariantNormalFamily K ↔ (∀ α : Y, (K α).Normal) ∧
      ∀ ⦃α β : Y⦄ (hle : β ≤ α) ⦃x : G α⦄, x ∈ K α → B.map hle x ∈ K β := Iff.rfl
end Semigroup

namespace InverseSemigroup
section NormalSubsets
variable {S : Type*} [InverseSemigroup S]
/-- A subset $N \subseteq S$ of an inverse semigroup is *normal* if $E(S) \subseteq N$, $N^*
\subseteq N$, $a \in N \land a a^* b \in N \to a b \in N$, and $a b \in N \to b a \in N$. -/
@[expose] def IsNormalSubset (N : Set S) : Prop :=
  idempotents S ⊆ N ∧ (∀ ⦃a : S⦄, a ∈ N → star a ∈ N) ∧
    (∀ ⦃a b : S⦄, a ∈ N → a * star a * b ∈ N → a * b ∈ N) ∧
    (∀ ⦃a b : S⦄, a * b ∈ N → b * a ∈ N)

/-- Definitional unfolding of `InverseSemigroup.IsNormalSubset`. -/
lemma isNormalSubset_def (N : Set S) : IsNormalSubset N =
    (idempotents S ⊆ N ∧ (∀ ⦃a : S⦄, a ∈ N → star a ∈ N) ∧
      (∀ ⦃a b : S⦄, a ∈ N → a * star a * b ∈ N → a * b ∈ N) ∧
      (∀ ⦃a b : S⦄, a * b ∈ N → b * a ∈ N)) := rfl

@[simp, grind =] theorem isNormalSubset_iff {N : Set S} : IsNormalSubset N ↔
    idempotents S ⊆ N ∧ (∀ ⦃a : S⦄, a ∈ N → star a ∈ N) ∧
      (∀ ⦃a b : S⦄, a ∈ N → a * star a * b ∈ N → a * b ∈ N) ∧
      (∀ ⦃a b : S⦄, a * b ∈ N → b * a ∈ N) := Iff.rfl
section NormalSubsetProjections
variable {N : Set S}
lemma IsNormalSubset.idempotents_subset (hN : IsNormalSubset N) : idempotents S ⊆ N := hN.1

lemma IsNormalSubset.idempotent_mem (hN : IsNormalSubset N) {e : S} (he : e ∈ idempotents S) :
    e ∈ N := hN.1 he

lemma IsNormalSubset.star_mem (hN : IsNormalSubset N) {a : S} (ha : a ∈ N) : star a ∈ N := hN.2.1 ha

lemma IsNormalSubset.mul_mem_of_mul_star_mul_mem (hN : IsNormalSubset N) {a b : S} (ha : a ∈ N)
    (hab : a * star a * b ∈ N) : a * b ∈ N := hN.2.2.1 ha hab

lemma IsNormalSubset.mul_comm_mem (hN : IsNormalSubset N) {a b : S} (hab : a * b ∈ N) :
    b * a ∈ N := hN.2.2.2 hab

/-- Every normal subset of an inverse semigroup is closed under multiplication. -/
theorem IsNormalSubset.mul_mem (hN : IsNormalSubset N) {a b : S} (ha : a ∈ N) (hb : b ∈ N) :
    a * b ∈ N := hN.mul_mem_of_mul_star_mul_mem ha <| hN.mul_comm_mem <|
  hN.mul_mem_of_mul_star_mul_mem hb (hN.idempotent_mem
    (mul_mem_idempotents (mul_star_self_mem_idempotents b) (mul_star_self_mem_idempotents a)))

/-- Every normal subset of an inverse semigroup is an inverse subsemigroup. -/
theorem IsNormalSubset.isInverseSubsemigroup (hN : IsNormalSubset N) : IsInverseSubsemigroup N :=
  ⟨fun _ _ ha hb ↦ hN.mul_mem ha hb, fun _ ha ↦ hN.star_mem ha⟩

/-- Every normal subset is closed under conjugation $n \mapsto a^* n a$. -/
theorem IsNormalSubset.star_conj_mem (hN : IsNormalSubset N) {n : S} (hn : n ∈ N) (a : S) :
    star a * n * a ∈ N := by
  have hna : (n * a) * star a ∈ N := by
    rw [mul_assoc]; exact hN.mul_mem hn (hN.idempotent_mem (mul_star_self_mem_idempotents a))
  simpa only [mul_assoc] using hN.mul_comm_mem hna

/-- Every normal subset is closed under conjugation $n \mapsto a n a^*$. -/
theorem IsNormalSubset.conj_star_mem (hN : IsNormalSubset N) {n : S} (hn : n ∈ N) (a : S) :
    a * n * star a ∈ N := by simpa only [star_star] using hN.star_conj_mem hn (star a)

/-- For any normal subset $N \subseteq S$, $a^* b \in N$ if and only if $a b^* \in N$. -/
theorem IsNormalSubset.star_mul_mem_iff_mul_star_mem (hN : IsNormalSubset N) {a b : S} :
    star a * b ∈ N ↔ a * star b ∈ N :=
  ⟨fun h ↦ by simpa only [star_mul, star_star] using hN.star_mem (hN.mul_comm_mem h),
    fun h ↦ hN.mul_comm_mem (by simpa only [star_mul, star_star] using hN.star_mem h)⟩

/-- In a Clifford semigroup, $N \subseteq S$ is normal iff $E(S) \subseteq N$, $N$ is an inverse
subsemigroup, and $N$ is closed under conjugation $n \mapsto a^* n a$. -/
theorem _root_.Semigroup.IsCliffordSemigroup.isNormalSubset_iff
    (hC : Semigroup.IsCliffordSemigroup S) : IsNormalSubset N ↔ idempotents S ⊆ N ∧
      IsInverseSubsemigroup N ∧ ∀ ⦃n : S⦄, n ∈ N → ∀ a : S, star a * n * a ∈ N :=
  ⟨fun hN ↦ ⟨hN.idempotents_subset, hN.isInverseSubsemigroup, fun _ hn a ↦ hN.star_conj_mem hn a⟩,
    fun ⟨hE, hSub, hConj⟩ ↦ ⟨hE, fun _ ha ↦ hSub.star_mem ha, fun a b ha hab ↦
      ((mul_assoc a (a * star a) b).symm.trans (congrArg (· * b) (hC.mul_idem_self a))) ▸
        hSub.mul_mem ha hab,
      fun a b hab ↦ hC.star_mul_mul_self a b ▸ hConj hab a⟩⟩
end NormalSubsetProjections
/-- In a Clifford semigroup, the set of idempotents $E(S)$ is a normal subset. -/
theorem isNormalSubset_idempotents (hC : Semigroup.IsCliffordSemigroup S) :
    IsNormalSubset (idempotents S) :=
  ⟨Set.Subset.rfl, fun _ he ↦ (star_eq_self_of_mem_idempotents he).symm ▸ he,
    fun e _ he heb ↦ by rwa [star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he] at heb,
    fun _ _ hab ↦ (hC.comm_of_mul_mem_idempotents hab).symm ▸ hab⟩
end NormalSubsets

/-- The whole inverse semigroup `Set.univ` is a normal subset. -/
theorem isNormalSubset_univ (S : Type*) [InverseSemigroup S] : IsNormalSubset (Set.univ : Set S) :=
  ⟨Set.subset_univ _, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- Bundled normal subset of an inverse semigroup $S$. -/
@[ext] structure CliffordNormalSubset (S : Type*) [InverseSemigroup S] where
  /-- Underlying carrier subset of `S`. -/
  carrier : Set S
  /-- Containment of all idempotents of `S`. -/
  idempotents_subset' : idempotents S ⊆ carrier
  /-- Closure under `star`. -/
  star_mem' : ∀ ⦃a : S⦄, a ∈ carrier → star a ∈ carrier
  /-- Left-idempotent absorption into `carrier`. -/
  mul_mem_of_mul_star_mul_mem' :
    ∀ ⦃a b : S⦄, a ∈ carrier → a * star a * b ∈ carrier → a * b ∈ carrier
  /-- Symmetry of product membership in `carrier`. -/
  mul_comm_mem' : ∀ ⦃a b : S⦄, a * b ∈ carrier → b * a ∈ carrier

namespace CliffordNormalSubset
section BundledAPI
variable {S : Type*} [InverseSemigroup S]
/-- `SetLike` instance on `CliffordNormalSubset S`. -/
instance instSetLike : SetLike (CliffordNormalSubset S) S :=
  ⟨carrier, fun _ _ ↦ CliffordNormalSubset.ext⟩

/-- Inclusion partial order on `CliffordNormalSubset S`. -/
instance instPartialOrder : PartialOrder (CliffordNormalSubset S) :=
  PartialOrder.ofSetLike (CliffordNormalSubset S)

/-- Greatest normal subset `Set.univ` of `S`. -/
instance instTop : Top (CliffordNormalSubset S) :=
  ⟨⟨Set.univ, Set.subset_univ _, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩⟩

/-- `CliffordNormalSubset S` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (CliffordNormalSubset S) := ⟨⊤⟩

/-- The carrier of any bundled `CliffordNormalSubset` satisfies `IsNormalSubset`. -/
theorem isNormalSubset_coe (N : CliffordNormalSubset S) : IsNormalSubset (N : Set S) :=
  ⟨N.idempotents_subset', N.star_mem', N.mul_mem_of_mul_star_mul_mem', N.mul_comm_mem'⟩

/-- Construct a bundled `CliffordNormalSubset S` from `IsNormalSubset N`. -/
@[expose] def ofSet {N : Set S} (hN : IsNormalSubset N) : CliffordNormalSubset S :=
  ⟨N, hN.1, hN.2.1, hN.2.2.1, hN.2.2.2⟩

@[simp, grind =] lemma coe_ofSet {N : Set S} (hN : IsNormalSubset N) : (ofSet hN : Set S) = N := rfl

@[simp, grind =] lemma mem_ofSet_iff {N : Set S} (hN : IsNormalSubset N) {a : S} :
    a ∈ ofSet hN ↔ a ∈ N := Iff.rfl

@[simp, grind =] lemma coe_top : ((⊤ : CliffordNormalSubset S) : Set S) = Set.univ := rfl

/-- Underlying `InverseSubsemigroup S` of a bundled `CliffordNormalSubset S`. -/
@[expose] def toInverseSubsemigroup (N : CliffordNormalSubset S) : InverseSubsemigroup S :=
  InverseSubsemigroup.ofSet N.isNormalSubset_coe.isInverseSubsemigroup

@[simp, grind =] lemma coe_toInverseSubsemigroup (N : CliffordNormalSubset S) :
    (N.toInverseSubsemigroup : Set S) = (N : Set S) := rfl

/-- Least normal subset `idempotents S` of a Clifford semigroup `S`. -/
@[expose] def bot (hC : Semigroup.IsCliffordSemigroup S) : CliffordNormalSubset S :=
  ofSet (isNormalSubset_idempotents hC)

@[simp, grind =] lemma coe_bot (hC : Semigroup.IsCliffordSemigroup S) :
    (bot hC : Set S) = idempotents S := rfl

/-- `idempotents S` is contained in every `CliffordNormalSubset S`. -/
theorem bot_le (hC : Semigroup.IsCliffordSemigroup S) (N : CliffordNormalSubset S) : bot hC ≤ N :=
  N.idempotents_subset'
end BundledAPI
end CliffordNormalSubset

section GroupAndStrongSemilatticeNormalSubsets
open _root_.Semigroup
private theorem isNormalSubset_of_normal_subgroup {G : Type*} [Group G] (H : Subgroup G)
    [hH : H.Normal] : IsNormalSubset ({x : GroupAsInverseSemigroup G | x.val ∈ H} : Set _) := by
  refine (GroupAsInverseSemigroup.isCliffordSemigroup G).isNormalSubset_iff.mpr
    ⟨fun e he ↦ ?_, ⟨fun _ _ ha hb ↦ H.mul_mem ha hb, fun _ ha ↦ H.inv_mem ha⟩, fun n hn a ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, mul_left_cancel (he.trans (mul_one e).symm)]; exact H.one_mem
  · rw [Set.mem_ofPred_eq]; change a.val⁻¹ * n.val * a.val ∈ H
    simpa only [inv_inv] using hH.conj_mem n.val hn a.val⁻¹

/-- Order isomorphism between normal subsets of `GroupAsInverseSemigroup G` and normal subgroups. -/
@[expose] def cliffordNormalSubsetGroupOrderIso (G : Type*) [Group G] :
    CliffordNormalSubset (GroupAsInverseSemigroup G) ≃o {H : Subgroup G // H.Normal} where
  toFun N := ⟨{ carrier := {g : G | (⟨g⟩ : GroupAsInverseSemigroup G) ∈ N}
                one_mem' := by exact N.isNormalSubset_coe.idempotent_mem (mul_one _)
                mul_mem' := fun ha hb ↦ by exact N.isNormalSubset_coe.mul_mem ha hb
                inv_mem' := fun ha ↦ by exact N.isNormalSubset_coe.star_mem ha },
    by exact ⟨fun _ hn g ↦ N.isNormalSubset_coe.conj_star_mem hn ⟨g⟩⟩⟩
  invFun H := CliffordNormalSubset.ofSet (N := {x | x.val ∈ H.val})
    (by exact @isNormalSubset_of_normal_subgroup G _ H.val H.property)
  left_inv N := CliffordNormalSubset.ext (Set.ext fun ⟨_⟩ ↦ Iff.rfl)
  right_inv _ := Subtype.ext (Subgroup.ext fun _ ↦ Iff.rfl)
  map_rel_iff' := ⟨fun h ⟨_⟩ hg ↦ h hg, fun h _ hg ↦ h hg⟩

@[simp, grind =] lemma mem_cliffordNormalSubsetGroupOrderIso_iff {G : Type*} [Group G]
    (N : CliffordNormalSubset (GroupAsInverseSemigroup G)) (g : G) :
    g ∈ (cliffordNormalSubsetGroupOrderIso G N).val ↔ (⟨g⟩ : GroupAsInverseSemigroup G) ∈ N :=
        Iff.rfl

@[simp, grind =] lemma mem_cliffordNormalSubsetGroupOrderIso_symm_iff {G : Type*} [Group G]
    (H : {H : Subgroup G // H.Normal}) (x : GroupAsInverseSemigroup G) :
    x ∈ (cliffordNormalSubsetGroupOrderIso G).symm H ↔ x.val ∈ H.val := Iff.rfl

/-- On `GroupAsInverseSemigroup G`, normal subsets are preimages of normal subgroups of `G`. -/
theorem isNormalSubset_groupAsInverseSemigroup_iff {G : Type*} [Group G]
    {N : Set (GroupAsInverseSemigroup G)} : IsNormalSubset N ↔
      ∃ H : Subgroup G, H.Normal ∧ {x : GroupAsInverseSemigroup G | x.val ∈ H} = N :=
  ⟨fun hN ↦ let H := cliffordNormalSubsetGroupOrderIso G (CliffordNormalSubset.ofSet hN)
    ⟨H.val, H.property, Set.ext fun ⟨_⟩ ↦ Iff.rfl⟩, fun ⟨H, hH, hEq⟩ ↦
    hEq ▸ @isNormalSubset_of_normal_subgroup G _ H hH⟩

section StrongSemilatticeFibers
variable {Y : Type*} [SemilatticeInf Y] {G : Y → Type*} [∀ α, Group (G α)]
  (B : StrongSemilatticeBundle Y G)
private lemma fiber_one_mem {N : Set (StrongSemilattice B.toGroupInverse)}
    (hN : IsNormalSubset N) (α : Y) : (⟨α, ⟨1⟩⟩ : StrongSemilattice B.toGroupInverse) ∈ N :=
  hN.idempotent_mem <| StrongSemilattice.mem_idempotents_iff.mpr (mul_one _)

private lemma fiber_mul_mem {N : Set (StrongSemilattice B.toGroupInverse)}
    (hN : IsNormalSubset N) (α : Y) {a b : G α}
    (ha : (⟨α, ⟨a⟩⟩ : StrongSemilattice B.toGroupInverse) ∈ N)
    (hb : (⟨α, ⟨b⟩⟩ : StrongSemilattice B.toGroupInverse) ∈ N) :
    (⟨α, ⟨a * b⟩⟩ : StrongSemilattice B.toGroupInverse) ∈ N := by
  have hm := hN.mul_mem ha hb; rwa [StrongSemilattice.mk_mul_mk] at hm

private lemma fiber_conj_mem {N : Set (StrongSemilattice B.toGroupInverse)}
    (hN : IsNormalSubset N) (α : Y) (n : G α)
    (hn : (⟨α, ⟨n⟩⟩ : StrongSemilattice B.toGroupInverse) ∈ N) (g : G α) :
    (⟨α, ⟨g * n * g⁻¹⟩⟩ : StrongSemilattice B.toGroupInverse) ∈ N := by
  have hc : (⟨α, ⟨g⟩⟩ : StrongSemilattice B.toGroupInverse) * ⟨α, ⟨n⟩⟩ * ⟨α, ⟨g⁻¹⟩⟩ ∈ N :=
    hN.conj_star_mem hn ⟨α, ⟨g⟩⟩
  rwa [StrongSemilattice.mk_mul_mk, StrongSemilattice.mk_mul_mk] at hc

private lemma fiber_maps_to {N : Set (StrongSemilattice B.toGroupInverse)}
    (hN : IsNormalSubset N) {α β : Y} (hle : β ≤ α) {x : G α}
    (hx : (⟨α, ⟨x⟩⟩ : StrongSemilattice B.toGroupInverse) ∈ N) :
    (⟨β, ⟨B.map hle x⟩⟩ : StrongSemilattice B.toGroupInverse) ∈ N := by
  have hm := hN.mul_mem hx (fiber_one_mem B hN β)
  have hprod : (⟨α, ⟨x⟩⟩ : StrongSemilattice B.toGroupInverse) * ⟨β, ⟨1⟩⟩ = ⟨β, ⟨B.map hle x⟩⟩ := by
    rw [StrongSemilattice.mul_of_le hle]
    exact congrArg (StrongSemilattice.mk β) (GroupAsInverseSemigroup.ext (mul_one (B.map hle x)))
  rwa [hprod] at hm

private theorem isNormalSubset_of_isInvariantNormalFamily {K : ∀ α : Y, Subgroup (G α)}
    (hK : B.IsInvariantNormalFamily K) :
    IsNormalSubset ({p : StrongSemilattice B.toGroupInverse | p.val.val ∈ K p.idx} : Set _) := by
  refine (StrongSemilattice.isCliffordSemigroup_of_group B).isNormalSubset_iff.mpr
    ⟨?_, ⟨fun ⟨α, ⟨_⟩⟩ ⟨β, ⟨_⟩⟩ ha hb ↦ (K (α ⊓ β)).mul_mem (hK.2 inf_le_left ha)
        (hK.2 inf_le_right hb), fun ⟨α, ⟨_⟩⟩ ha ↦ (K α).inv_mem ha⟩, ?_⟩
  · rintro ⟨α, ⟨x⟩⟩ he
    have hx' : x = 1 := congrArg GroupAsInverseSemigroup.val <|
      mul_left_cancel ((StrongSemilattice.mem_idempotents_iff.mp he).trans (mul_one _).symm)
    simpa only [Set.mem_ofPred_eq, hx'] using (K α).one_mem
  · rintro ⟨α, ⟨n⟩⟩ hn ⟨β, ⟨a⟩⟩
    let γ : Y := (β ⊓ α) ⊓ β
    have hconj : (B.map (inf_le_right : γ ≤ β) a)⁻¹ *
        B.map (inf_le_left : γ ≤ β ⊓ α) (B.map inf_le_right n) *
        B.map (inf_le_right : γ ≤ β) a ∈ K γ := by
      simpa only [inv_inv] using (hK.1 γ).conj_mem _
        (hK.2 inf_le_left (hK.2 inf_le_right hn)) (B.map (inf_le_right : γ ≤ β) a)⁻¹
    change B.map (inf_le_left : γ ≤ β ⊓ α) (B.map inf_le_left a⁻¹ * B.map inf_le_right n) *
      B.map (inf_le_right : γ ≤ β) a ∈ K γ
    rwa [map_mul, B.map_comp, B.map_inv_of_group]

/-- Order isomorphism between normal subsets of `StrongSemilattice B.toGroupInverse` and invariant
families of normal subgroups of `B`. -/
@[expose] def cliffordNormalSubsetStrongSemilatticeOrderIso :
    CliffordNormalSubset (StrongSemilattice B.toGroupInverse) ≃o
      {K : ∀ α : Y, Subgroup (G α) // B.IsInvariantNormalFamily K} where
  toFun N := ⟨fun α ↦
      { carrier := {x : G α | (⟨α, ⟨x⟩⟩ : StrongSemilattice B.toGroupInverse) ∈ N}
        one_mem' := by exact fiber_one_mem B N.isNormalSubset_coe α
        mul_mem' := fun ha hb ↦ by exact fiber_mul_mem B N.isNormalSubset_coe α ha hb
        inv_mem' := fun ha ↦ by exact N.isNormalSubset_coe.star_mem ha },
    by exact ⟨fun α ↦ ⟨fiber_conj_mem B N.isNormalSubset_coe α⟩,
      fun _ _ hle _ hx ↦ fiber_maps_to B N.isNormalSubset_coe hle hx⟩⟩
  invFun K := CliffordNormalSubset.ofSet (N := {p | p.val.val ∈ K.val p.idx})
    (by exact isNormalSubset_of_isInvariantNormalFamily B K.property)
  left_inv N := CliffordNormalSubset.ext (Set.ext fun ⟨_, ⟨_⟩⟩ ↦ Iff.rfl)
  right_inv _ := Subtype.ext (funext fun _ ↦ Subgroup.ext fun _ ↦ Iff.rfl)
  map_rel_iff' := ⟨fun h ⟨α, ⟨_⟩⟩ hx ↦ h α hx, fun h _ _ hx ↦ h hx⟩

@[simp, grind =] lemma mem_cliffordNormalSubsetStrongSemilatticeOrderIso_iff
    (N : CliffordNormalSubset (StrongSemilattice B.toGroupInverse)) (α : Y) (x : G α) :
    x ∈ (cliffordNormalSubsetStrongSemilatticeOrderIso B N).val α ↔
      (⟨α, ⟨x⟩⟩ : StrongSemilattice B.toGroupInverse) ∈ N := Iff.rfl

@[simp, grind =] lemma mem_cliffordNormalSubsetStrongSemilatticeOrderIso_symm_iff
    (K : {K : ∀ α : Y, Subgroup (G α) // B.IsInvariantNormalFamily K})
    (p : StrongSemilattice B.toGroupInverse) :
    p ∈ (cliffordNormalSubsetStrongSemilatticeOrderIso B).symm K ↔ p.val.val ∈ K.val p.idx :=
        Iff.rfl

/-- **Strong semilattice fiber characterization of normal subsets** on
`StrongSemilattice B.toGroupInverse`. -/
theorem isNormalSubset_strongSemilattice_iff {N : Set (StrongSemilattice B.toGroupInverse)} :
    IsNormalSubset N ↔ ∃ K : ∀ α : Y, Subgroup (G α),
      B.IsInvariantNormalFamily K ∧ ∀ α : Y, (K α : Set (G α)) = {x : G α | ⟨α, ⟨x⟩⟩ ∈ N} := by
  refine ⟨fun hN ↦ ?_, fun ⟨K, hK, hfib⟩ ↦ ?_⟩
  · let K := cliffordNormalSubsetStrongSemilatticeOrderIso B (CliffordNormalSubset.ofSet hN)
    exact ⟨K.val, K.property, fun _ ↦ rfl⟩
  · have hEq : ({p : StrongSemilattice B.toGroupInverse | p.val.val ∈ K p.idx} : Set _) = N := by
      ext ⟨α, ⟨x⟩⟩; change x ∈ (K α : Set (G α)) ↔ ⟨α, ⟨x⟩⟩ ∈ N; rw [hfib α]; rfl
    exact hEq ▸ isNormalSubset_of_isInvariantNormalFamily B hK
end StrongSemilatticeFibers
end GroupAndStrongSemilatticeNormalSubsets

section NormalCongruence
variable {S : Type*} [InverseSemigroup S] (hC : Semigroup.IsCliffordSemigroup S) {N : Set S}
  (hN : IsNormalSubset N)
/-- Idempotent-separating congruence $\rho_N$ associated to a normal subset $N$ of a Clifford
semigroup $S$, defined by $a \mathrel{\rho_N} b \iff \mathrm{idem}\, a = \mathrm{idem}\, b \land
a^* b \in N$. -/
@[expose] def normalCon : Con S where
  r a b := idem a = idem b ∧ star a * b ∈ N
  iseqv :=
    { refl := fun a ↦ ⟨rfl, hN.idempotent_mem (star_mul_self_mem_idempotents a)⟩
      symm := fun ⟨hid, hmem⟩ ↦
        ⟨hid.symm, by simpa only [star_mul, star_star] using hN.star_mem hmem⟩
      trans := fun {a b c} ⟨hid₁, hm₁⟩ ⟨hid₂, hm₂⟩ ↦ ⟨hid₁.trans hid₂, by
        have hprod : (star a * b) * (star b * c) ∈ N := hN.mul_mem hm₁ hm₂
        have heq : (star a * b) * (star b * c) = star a * c := by
          calc (star a * b) * (star b * c) = star a * ((b * star b) * c) := by simp only [mul_assoc]
            _ = star a * c := by rw [← idem_def b, hid₂, idem_mul_self c]
        rwa [heq] at hprod⟩ }
  mul' := by
    rintro a₁ b₁ a₂ b₂ ⟨hid₁, hm₁⟩ ⟨hid₂, hm₂⟩
    refine ⟨by rw [hC.idem_mul, hC.idem_mul, hid₁, hid₂], ?_⟩
    have hprod : (star a₂ * (star a₁ * b₁) * a₂) * (star a₂ * b₂) ∈ N :=
      hN.mul_mem (hN.star_conj_mem hm₁ a₂) hm₂
    have heq : (star a₂ * (star a₁ * b₁) * a₂) * (star a₂ * b₂) = star (a₁ * a₂) * (b₁ * b₂) := by
      calc (star a₂ * (star a₁ * b₁) * a₂) * (star a₂ * b₂)
          = star a₂ * (star a₁ * b₁) * ((a₂ * star a₂) * b₂) := by simp only [mul_assoc]
        _ = star (a₁ * a₂) * (b₁ * b₂) := by
          rw [← idem_def a₂, hid₂, idem_mul_self b₂, star_mul]; simp only [mul_assoc]
    rwa [heq] at hprod

/-- Definitional expansion of `InverseSemigroup.normalCon`. -/
lemma normalCon_def (a b : S) : normalCon hC hN a b ↔ idem a = idem b ∧ star a * b ∈ N := Iff.rfl

@[simp, grind =] theorem normalCon_rel_iff {a b : S} :
    normalCon hC hN a b ↔ idem a = idem b ∧ star a * b ∈ N := Iff.rfl

/-- Right-star characterization: $a \mathrel{\rho_N} b \iff \mathrm{idem}\, a = \mathrm{idem}\, b
\land a b^* \in N$. -/
theorem normalCon_rel_iff_mul_star {a b : S} :
    normalCon hC hN a b ↔ idem a = idem b ∧ a * star b ∈ N :=
  and_congr_right' hN.star_mul_mem_iff_mul_star_mem

/-- The congruence `normalCon hC hN` is idempotent-separating. -/
theorem isIdempotentSeparating_normalCon : (normalCon hC hN).IsIdempotentSeparating :=
  fun _ _ he hf hrel ↦ by
    have hid := hrel.1; rwa [idem_eq_self_of_mem_idempotents he, idem_eq_self_of_mem_idempotents hf]
      at hid

/-- The quotient of a Clifford semigroup $S$ by `normalCon hC hN` is a Clifford semigroup. -/
theorem isCliffordSemigroup_normalCon_quotient :
    Semigroup.IsCliffordSemigroup (normalCon hC hN).Quotient := hC.quotient (normalCon hC hN)

/-- Canonical order isomorphism $E(S) \simeq_o E(S / \rho_N)$ induced by `normalCon hC hN`. -/
@[expose] def normalConIdempotentOrderIso :
    Semigroup.IdempotentPoset S ≃o Semigroup.IdempotentPoset (normalCon hC hN).Quotient where
  toFun e := ⟨(e.val : (normalCon hC hN).Quotient), by
    rw [IsIdempotentElem, ← Con.coe_mul, e.isIdempotent.eq]⟩
  invFun q := Con.liftOn q.val (fun a ↦ ⟨idem a, idem_mem_idempotents a⟩)
    fun _ _ hab ↦ Semigroup.IdempotentPoset.ext hab.1
  left_inv e := Semigroup.IdempotentPoset.ext (idem_eq_self_of_mem_idempotents e.isIdempotent)
  right_inv := fun ⟨q, hq⟩ ↦ Con.induction_on q (fun a ha ↦ Semigroup.IdempotentPoset.ext <| by
    change ((idem a : S) : (normalCon hC hN).Quotient) = (a : (normalCon hC hN).Quotient)
    rw [idem_def, Con.coe_mul, ← Con.coe_star]; exact idem_eq_self_of_mem_idempotents ha) hq
  map_rel_iff' {e f} := by
    rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left, Semigroup.IdempotentPoset.le_iff_mul_eq_left]
    change ((e.val : (normalCon hC hN).Quotient) * f.val = e.val) ↔ e.val * f.val = e.val
    rw [← Con.coe_mul, (normalCon hC hN).eq]
    exact ⟨fun h ↦ isIdempotentSeparating_normalCon hC hN
        (mul_mem_idempotents e.isIdempotent f.isIdempotent) e.isIdempotent h,
      fun h ↦ by rw [h]; exact (normalCon hC hN).refl e.val⟩

@[simp, grind =] lemma normalConIdempotentOrderIso_apply_val (e : Semigroup.IdempotentPoset S) :
    (normalConIdempotentOrderIso hC hN e).val = (e.val : (normalCon hC hN).Quotient) := by rfl

@[simp, grind =] lemma normalConIdempotentOrderIso_symm_mk_val (a : S)
    (ha : IsIdempotentElem (a : (normalCon hC hN).Quotient)) :
    ((normalConIdempotentOrderIso hC hN).symm ⟨(a : (normalCon hC hN).Quotient), ha⟩).val =
      idem a := by rfl
end NormalCongruence
end InverseSemigroup
/-- An *additive inverse semigroup* is an additive semigroup with unary negation and subtraction
satisfying $a - b = a + (-b)$, $-(-a) = a$, $-(a + b) = -b + -a$, $a + (-a) + a = a$, and
commutativity of additive idempotents. -/
class AddInverseSemigroup (S : Type*) extends AddSemigroup S, Neg S, Sub S where
  /-- Subtraction is defined as $a - b = a + (-b)$. -/
  sub_eq_add_neg : ∀ a b : S, a - b = a + -b := by intros; rfl
  /-- Unary negation is involutive: $-(-a) = a$. -/
  neg_neg : ∀ a : S, -(-a) = a
  /-- Negation reverses addition: $-(a + b) = -b + -a$. -/
  neg_add_rev : ∀ a b : S, -(a + b) = -b + -a
  /-- Generalized additive inverse law $a + (-a) + a = a$. -/
  add_neg_add_self : ∀ a : S, a + -a + a = a
  /-- Any two additive idempotents commute. -/
  add_comm_of_idempotent : ∀ {e f : S}, e + e = e → f + f = f → e + f = f + e

/-- Every `AddInverseSemigroup` carries a canonical `InvolutiveNeg` structure. -/
instance (priority := 100) AddInverseSemigroup.toInvolutiveNeg {S : Type*}
    [AddInverseSemigroup S] : InvolutiveNeg S := ⟨AddInverseSemigroup.neg_neg⟩

/-- Every additive group `G` is an `AddInverseSemigroup` with zero data diamonds. -/
instance instAddInverseSemigroupOfAddGroup (G : Type*) [AddGroup G] :
    AddInverseSemigroup G where
  sub_eq_add_neg := sub_eq_add_neg
  neg_neg := neg_neg
  neg_add_rev := neg_add_rev
  add_neg_add_self a := by rw [add_neg_cancel, zero_add]
  add_comm_of_idempotent {_ _} he hf := by
    rw [add_left_cancel (he.trans (add_zero _).symm), add_left_cancel (hf.trans (add_zero _).symm)]

/-- Reinterpreting `AddInverseSemigroup S` equips `Multiplicative S` with `InverseSemigroup`. -/
instance instInverseSemigroupMultiplicative {S : Type*} [AddInverseSemigroup S] :
    InverseSemigroup (Multiplicative S) where
  star x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  star_involutive x := Multiplicative.ext (AddInverseSemigroup.neg_neg x.toAdd)
  star_mul x y := Multiplicative.ext (AddInverseSemigroup.neg_add_rev x.toAdd y.toAdd)
  mul_star_mul_self x := Multiplicative.ext (AddInverseSemigroup.add_neg_add_self x.toAdd)
  comm_of_idempotent {_ _} he hf := Multiplicative.ext <| AddInverseSemigroup.add_comm_of_idempotent
    (congrArg Multiplicative.toAdd he) (congrArg Multiplicative.toAdd hf)

@[simp, grind =] lemma Multiplicative.toAdd_star {S : Type*} [AddInverseSemigroup S]
    (x : Multiplicative S) : (star x).toAdd = -x.toAdd := rfl

lemma Multiplicative.star_ofAdd {S : Type*} [AddInverseSemigroup S] (x : S) :
    star (Multiplicative.ofAdd x) = Multiplicative.ofAdd (-x) := rfl

/-- Reinterpreting `InverseSemigroup S` equips `Additive S` with `AddInverseSemigroup`. -/
instance instAddInverseSemigroupAdditive {S : Type*} [InverseSemigroup S] :
    AddInverseSemigroup (Additive S) where
  neg x := Additive.ofMul (star (Additive.toMul x))
  sub x y := x + Additive.ofMul (star (Additive.toMul y))
  sub_eq_add_neg _ _ := rfl
  neg_neg x := Additive.ext (star_star x.toMul)
  neg_add_rev x y := Additive.ext (star_mul x.toMul y.toMul)
  add_neg_add_self x := Additive.ext (InverseSemigroup.mul_star_mul_self x.toMul)
  add_comm_of_idempotent {_ _} he hf := Additive.ext <| InverseSemigroup.comm_of_idempotent
    (congrArg Additive.toMul he) (congrArg Additive.toMul hf)

lemma Additive.toMul_neg_eq_star {S : Type*} [InverseSemigroup S] (x : Additive S) :
    (-x).toMul = star x.toMul := rfl

lemma Additive.ofMul_star {S : Type*} [InverseSemigroup S] (x : S) :
    Additive.ofMul (star x) = -Additive.ofMul x := rfl
namespace AddInverseSemigroup
/-- Set $E_+(S) = \{e \in S \mid e + e = e\}$ of additive idempotents of an additive semigroup. -/
@[expose] def idempotents (S : Type*) [AddSemigroup S] : Set S := {e : S | e + e = e}

/-- Definitional unfolding of `AddInverseSemigroup.idempotents`. -/
lemma idempotents_def (S : Type*) [AddSemigroup S] : idempotents S = {e : S | e + e = e} := rfl

@[simp, grind =] lemma mem_idempotents_iff {S : Type*} [AddSemigroup S] {e : S} :
    e ∈ idempotents S ↔ e + e = e := Iff.rfl

/-- An additive inverse semigroup $S$ is *additive Clifford* if every idempotent is central. -/
@[expose] def IsAddCliffordSemigroup (S : Type*) [AddInverseSemigroup S] : Prop :=
  ∀ e : S, e + e = e → ∀ x : S, e + x = x + e

/-- Definitional unfolding of `AddInverseSemigroup.IsAddCliffordSemigroup`. -/
lemma isAddCliffordSemigroup_def (S : Type*) [AddInverseSemigroup S] :
    IsAddCliffordSemigroup S = ∀ e : S, e + e = e → ∀ x : S, e + x = x + e := rfl

@[simp, grind =] theorem isAddCliffordSemigroup_iff {S : Type*} [AddInverseSemigroup S] :
    IsAddCliffordSemigroup S ↔ ∀ e : S, e + e = e → ∀ x : S, e + x = x + e := Iff.rfl

/-- Every additive group is an additive Clifford semigroup. -/
theorem isAddCliffordSemigroup_of_addGroup (G : Type*) [AddGroup G] : IsAddCliffordSemigroup G :=
  fun e he x ↦ by rw [add_left_cancel (he.trans (add_zero e).symm), zero_add, add_zero]

/-- Bridge between `IsAddCliffordSemigroup (Additive T)` and `Semigroup.IsCliffordSemigroup T`. -/
theorem isAddCliffordSemigroup_additive_iff {T : Type*} [InverseSemigroup T] :
    IsAddCliffordSemigroup (Additive T) ↔ Semigroup.IsCliffordSemigroup T :=
  ⟨fun h e he x ↦ congrArg Additive.toMul
      (h (Additive.ofMul e) (Additive.ext he) (Additive.ofMul x)),
    fun h e he x ↦ Additive.ext (h e.toMul (congrArg Additive.toMul he) x.toMul)⟩

section AddInverseAPI
variable {S : Type*} [AddInverseSemigroup S]
/-- Associated additive idempotent $a - a = a + (-a)$ of $a$ in an additive inverse semigroup. -/
@[expose] def idem (a : S) : S := a - a

/-- Definitional unfolding of `AddInverseSemigroup.idem`. -/
lemma idem_def (a : S) : idem a = a - a := rfl

/-- Formula `idem a = a + -a` in an additive inverse semigroup. -/
lemma idem_eq_add_neg (a : S) : idem a = a + -a := AddInverseSemigroup.sub_eq_add_neg a a

@[simp, grind =] lemma toAdd_idem (x : Multiplicative S) :
    (InverseSemigroup.idem x).toAdd = idem x.toAdd :=
  (AddInverseSemigroup.sub_eq_add_neg x.toAdd x.toAdd).symm

lemma ofAdd_idem (a : S) :
    Multiplicative.ofAdd (idem a) = InverseSemigroup.idem (Multiplicative.ofAdd a) :=
  Multiplicative.ext (toAdd_idem (Multiplicative.ofAdd a)).symm

/-- A subset $N \subseteq S$ of an additive inverse semigroup is *normal* if $E_+(S) \subseteq N$,
$-N \subseteq N$, $a \in N \land a + (-a) + b \in N \to a + b \in N$, and $a + b \in N \to
b + a \in N$. -/
@[expose] def IsNormalSubset (N : Set S) : Prop :=
  idempotents S ⊆ N ∧ (∀ ⦃a : S⦄, a ∈ N → -a ∈ N) ∧
    (∀ ⦃a b : S⦄, a ∈ N → a + -a + b ∈ N → a + b ∈ N) ∧
    (∀ ⦃a b : S⦄, a + b ∈ N → b + a ∈ N)

/-- Definitional unfolding of `AddInverseSemigroup.IsNormalSubset`. -/
lemma isNormalSubset_def (N : Set S) : IsNormalSubset N =
    (idempotents S ⊆ N ∧ (∀ ⦃a : S⦄, a ∈ N → -a ∈ N) ∧
      (∀ ⦃a b : S⦄, a ∈ N → a + -a + b ∈ N → a + b ∈ N) ∧
      (∀ ⦃a b : S⦄, a + b ∈ N → b + a ∈ N)) := rfl

@[simp, grind =] theorem isNormalSubset_iff {N : Set S} :
    IsNormalSubset N ↔ idempotents S ⊆ N ∧ (∀ ⦃a : S⦄, a ∈ N → -a ∈ N) ∧
      (∀ ⦃a b : S⦄, a ∈ N → a + -a + b ∈ N → a + b ∈ N) ∧
      (∀ ⦃a b : S⦄, a + b ∈ N → b + a ∈ N) := Iff.rfl

/-- Bridge between `IsAddCliffordSemigroup S` and
`Semigroup.IsCliffordSemigroup (Multiplicative S)`. -/
theorem isAddCliffordSemigroup_iff_multiplicative :
    IsAddCliffordSemigroup S ↔ Semigroup.IsCliffordSemigroup (Multiplicative S) :=
  ⟨fun h e he x ↦ Multiplicative.ext (h e.toAdd (congrArg Multiplicative.toAdd he) x.toAdd),
    fun h e he x ↦ congrArg Multiplicative.toAdd
      (h (Multiplicative.ofAdd e) (Multiplicative.ext he) (Multiplicative.ofAdd x))⟩

/-- An additive inverse semigroup $S$ is additive Clifford iff $x + (-x) = -x + x$ for all
$x \in S$. -/
theorem isAddCliffordSemigroup_iff_add_neg_eq_neg_add (S : Type*) [AddInverseSemigroup S] :
    IsAddCliffordSemigroup S ↔ ∀ x : S, x + -x = -x + x := by
  rw [isAddCliffordSemigroup_iff_multiplicative,
    ((Semigroup.isCliffordSemigroup_tfae (Multiplicative S)).out 1 2 :
      Semigroup.IsCliffordSemigroup (Multiplicative S) ↔
        ∀ q : Multiplicative S, q * star q = star q * q)]
  exact ⟨fun h x ↦ congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd x)),
    fun h q ↦ Multiplicative.ext (h q.toAdd)⟩

/-- Bridge between `AddInverseSemigroup.IsNormalSubset N` and
`InverseSemigroup.IsNormalSubset (Multiplicative.toAdd ⁻¹' N)`. -/
theorem isNormalSubset_iff_multiplicative {N : Set S} :
    IsNormalSubset N ↔ InverseSemigroup.IsNormalSubset (Multiplicative.toAdd ⁻¹' N) :=
  ⟨fun ⟨hE, hneg, hadd, hcomm⟩ ↦ ⟨fun _ he ↦ hE (congrArg Multiplicative.toAdd he),
      fun _ ha ↦ hneg ha, fun _ _ ha hab ↦ hadd ha hab, fun _ _ hab ↦ hcomm hab⟩,
    fun ⟨hE, hneg, hadd, hcomm⟩ ↦ ⟨fun _ he ↦ hE (Multiplicative.ext he),
      fun a ha ↦ hneg (a := Multiplicative.ofAdd a) ha,
      fun a b ha hab ↦ hadd (a := Multiplicative.ofAdd a) (b := Multiplicative.ofAdd b) ha hab,
      fun a b hab ↦ hcomm (a := Multiplicative.ofAdd a) (b := Multiplicative.ofAdd b) hab⟩⟩

/-- In an additive inverse semigroup, $-a + a + (-a) = -a$ for all $a \in S$. -/
@[simp, grind =] theorem neg_add_add_self (a : S) : -a + a + -a = -a :=
  congrArg Multiplicative.toAdd (InverseSemigroup.star_mul_self_mul_star (Multiplicative.ofAdd a))

/-- In an additive inverse semigroup, $a + (-a)$ is an additive idempotent. -/
theorem add_neg_mem_idempotents (a : S) : a + -a ∈ idempotents S := by
  rw [mem_idempotents_iff, ← add_assoc, AddInverseSemigroup.add_neg_add_self]

/-- In an additive inverse semigroup, $-a + a$ is an additive idempotent. -/
theorem neg_add_mem_idempotents (a : S) : -a + a ∈ idempotents S := by
  rw [mem_idempotents_iff, ← add_assoc, neg_add_add_self]

/-- Uniqueness of additive inverses: if $a + u + a = a$ and $u + a + u = u$, then $u = -a$. -/
theorem eq_neg_of_addInverse {a u : S} (h1 : a + u + a = a) (h2 : u + a + u = u) : u = -a :=
  congrArg Multiplicative.toAdd <|
    (InverseSemigroup.isSemigroupInverse_iff_eq_star
      (Multiplicative.ofAdd a) (Multiplicative.ofAdd u)).mp
      (_root_.isSemigroupInverse_iff.mpr ⟨Multiplicative.ext h1, Multiplicative.ext h2⟩)

/-- Every additive idempotent in an additive inverse semigroup satisfies $-e = e$. -/
theorem neg_eq_self_of_mem_idempotents {e : S} (he : e ∈ idempotents S) : -e = e :=
  (eq_neg_of_addInverse
    (by rw [mem_idempotents_iff.mp he, mem_idempotents_iff.mp he])
    (by rw [mem_idempotents_iff.mp he, mem_idempotents_iff.mp he])).symm

/-- The sum of two additive idempotents in an additive inverse semigroup is idempotent. -/
theorem add_mem_idempotents {e f : S} (he : e ∈ idempotents S) (hf : f ∈ idempotents S) :
    e + f ∈ idempotents S := by
  rw [mem_idempotents_iff]
  calc (e + f) + (e + f) = (e + e) + (f + f) := by
        rw [add_assoc e f (e + f), ← add_assoc f e f,
          AddInverseSemigroup.add_comm_of_idempotent hf he]; simp only [add_assoc]
    _ = e + f := by rw [mem_idempotents_iff.mp he, mem_idempotents_iff.mp hf]

/-- For every $a \in S$, `idem a` belongs to `idempotents S`. -/
theorem idem_mem_idempotents (a : S) : idem a ∈ idempotents S := by
  have h := congrArg Multiplicative.toAdd (InverseSemigroup.idem_mul_idem (Multiplicative.ofAdd a))
  rwa [toAdd_mul, toAdd_idem, toAdd_ofAdd] at h

@[simp, grind =] theorem idem_add_idem (a : S) : idem a + idem a = idem a := idem_mem_idempotents a

@[simp, grind =] theorem neg_idem (a : S) : -idem a = idem a := by
  have h := congrArg Multiplicative.toAdd (InverseSemigroup.star_idem (Multiplicative.ofAdd a))
  rwa [Multiplicative.toAdd_star, toAdd_idem, toAdd_ofAdd] at h

@[simp, grind =] theorem idem_idem (a : S) : idem (idem a) = idem a := by
  have h := congrArg Multiplicative.toAdd (InverseSemigroup.idem_idem (Multiplicative.ofAdd a))
  rwa [toAdd_idem, toAdd_idem, toAdd_ofAdd] at h

/-- In any additive inverse semigroup, $(a - a) + a = a$. -/
@[simp, grind =] theorem idem_add_self (a : S) : idem a + a = a := by
  rw [idem_eq_add_neg, AddInverseSemigroup.add_neg_add_self]

/-- In an additive Clifford semigroup, $a - a = -a + a$ for every $a \in S$. -/
theorem IsAddCliffordSemigroup.idem_eq_neg_add (hC : IsAddCliffordSemigroup S) (a : S) :
    idem a = -a + a := by
  have h := congrArg Multiplicative.toAdd <|
    (isAddCliffordSemigroup_iff_multiplicative.mp hC).idem_eq_star_mul (Multiplicative.ofAdd a)
  rwa [toAdd_idem, toAdd_mul, Multiplicative.toAdd_star, toAdd_ofAdd] at h

/-- In an additive Clifford semigroup, $a + (a - a) = a$ for every $a \in S$. -/
theorem IsAddCliffordSemigroup.add_idem_self (hC : IsAddCliffordSemigroup S) (a : S) :
    a + idem a = a := by
  rw [hC.idem_eq_neg_add a, ← add_assoc, AddInverseSemigroup.add_neg_add_self]

/-- Every additive homomorphism between additive inverse semigroups preserves negation. -/
theorem map_neg {T : Type*} [AddInverseSemigroup T] (f : AddHom S T) (x : S) :
    f (-x) = -f x := by
  let fm : Multiplicative S →ₙ* Multiplicative T :=
    ⟨fun a ↦ Multiplicative.ofAdd (f a.toAdd),
      fun a b ↦ Multiplicative.ext (f.map_add a.toAdd b.toAdd)⟩
  exact congrArg Multiplicative.toAdd (InverseSemigroup.map_star fm (Multiplicative.ofAdd x))
end AddInverseAPI
end AddInverseSemigroup

section NontrivialWitnesses
open Semigroup
/-- The bicyclic monoid is a `[Nontrivial]` inverse semigroup that is not a Clifford semigroup. -/
theorem Semigroup.BicyclicMonoid.not_isCliffordSemigroup :
    ¬ IsCliffordSemigroup BicyclicMonoid := fun hC ↦ BicyclicMonoid.not_comm <| by
  simpa only [BicyclicMonoid.star_p] using hC.mul_star_eq_star_mul BicyclicMonoid.p

/-- Positive and negative `[Nontrivial]` witnesses for `InverseSemigroup.IsNormalSubset` on
`Equiv.Perm (Fin 3)`. -/
theorem InverseSemigroup.exists_normal_and_not_normal_subset_perm_fin3 :
    let G := GroupAsInverseSemigroup (Equiv.Perm (Fin 3))
    Nontrivial G ∧ InverseSemigroup.IsNormalSubset (InverseSemigroup.idempotents G) ∧
      InverseSemigroup.idempotents G ≠ Set.univ ∧
      ∃ M : Set G, InverseSemigroup.idempotents G ⊆ M ∧
        InverseSemigroup.IsInverseSubsemigroup M ∧ ¬ InverseSemigroup.IsNormalSubset M := by
  let G := GroupAsInverseSemigroup (Equiv.Perm (Fin 3))
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hτ1 : τ ≠ 1 := fun h ↦ by
    have h0 : τ 0 = (1 : Equiv.Perm (Fin 3)) 0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h
    revert h0; decide
  have hτ2 : τ * τ = 1 := by ext i; fin_cases i <;> decide
  have hτ_inv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right hτ2
  refine ⟨⟨⟨⟨1⟩, ⟨τ⟩, fun h ↦ hτ1 (congrArg GroupAsInverseSemigroup.val h).symm⟩⟩,
    InverseSemigroup.isNormalSubset_idempotents (GroupAsInverseSemigroup.isCliffordSemigroup _),
    fun hEq ↦ ?_, ⟨{⟨1⟩, ⟨τ⟩}, fun e he ↦ Or.inl (mul_left_cancel (he.trans (mul_one e).symm)),
      ⟨?_, ?_⟩, fun hN ↦ ?_⟩⟩
  · have hmem : (⟨τ⟩ : G) ∈ InverseSemigroup.idempotents G := hEq.symm ▸ Set.mem_univ _
    exact hτ1 (hτ2.symm.trans (congrArg GroupAsInverseSemigroup.val hmem)).symm
  · rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (GroupAsInverseSemigroup.ext hτ2)
  · rintro _ (rfl | rfl)
    · exact Or.inl (GroupAsInverseSemigroup.ext (inv_one (G := Equiv.Perm (Fin 3))))
    · exact Or.inr (GroupAsInverseSemigroup.ext hτ_inv)
  · rcases hN.star_conj_mem (Or.inr rfl : (⟨τ⟩ : G) ∈ ({⟨1⟩, ⟨τ⟩} : Set G)) ⟨σ⟩ with h1 | h2
    · have hv : (σ⁻¹ * τ * σ) 0 = (1 : Equiv.Perm (Fin 3)) 0 := congrArg (fun x : G ↦ x.val 0) h1
      revert hv; decide
    · have hv : (σ⁻¹ * τ * σ) 0 = τ 0 := congrArg (fun x : G ↦ x.val 0) h2
      revert hv; decide

/-- Positive and negative `[Nontrivial]` witnesses for `Con.IsIdempotentSeparating` on a strong
semilattice of groups over `Bool`. -/
theorem Con.exists_nontrivial_isIdempotentSeparating_and_not :
    let B := StrongSemilatticeBundle.const Bool (Multiplicative (ZMod 2))
    let S := StrongSemilattice B.toGroupInverse
    Nontrivial S ∧ (∃ c : Con S, c ≠ ⊥ ∧ c.IsIdempotentSeparating) ∧
      ¬ (⊤ : Con S).IsIdempotentSeparating := by
  let B := StrongSemilatticeBundle.const Bool (Multiplicative (ZMod 2))
  let S := StrongSemilattice B.toGroupInverse
  have hC := StrongSemilattice.isCliffordSemigroup_of_group B
  let c := InverseSemigroup.normalCon hC (InverseSemigroup.isNormalSubset_univ S)
  let x₀ : S := ⟨true, ⟨Multiplicative.ofAdd (0 : ZMod 2)⟩⟩
  let x₁ : S := ⟨true, ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩⟩
  have hxne : x₀ ≠ x₁ := fun h ↦ by
    have hv := congrArg (fun p : S ↦ Multiplicative.toAdd p.val.val) h; revert hv; decide
  refine ⟨⟨⟨x₀, x₁, hxne⟩⟩, ⟨c, fun hc ↦ hxne ?_,
      InverseSemigroup.isIdempotentSeparating_normalCon hC _⟩, fun htop ↦ ?_⟩
  · have hrel : c x₀ x₁ := (InverseSemigroup.normalCon_rel_iff hC _).mpr ⟨by
      change (⟨true, ⟨Multiplicative.ofAdd (0 : ZMod 2)⟩⟩ : S) *
          ⟨true, ⟨(Multiplicative.ofAdd (0 : ZMod 2))⁻¹⟩⟩ =
        ⟨true, ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩⟩ *
          ⟨true, ⟨(Multiplicative.ofAdd (1 : ZMod 2))⁻¹⟩⟩
      rw [StrongSemilattice.mk_mul_mk, StrongSemilattice.mk_mul_mk]
      exact congrArg (StrongSemilattice.mk true) (GroupAsInverseSemigroup.ext (by
        change Multiplicative.ofAdd (0 : ZMod 2) * (Multiplicative.ofAdd 0)⁻¹ =
          Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 1)⁻¹
        rw [mul_inv_cancel, mul_inv_cancel])), trivial⟩
    have hbot : (⊥ : Con S) x₀ x₁ := hc ▸ hrel; exact hbot
  · have he₀ : IsIdempotentElem (⟨false, ⟨1⟩⟩ : S) :=
      StrongSemilattice.isIdempotentElem_iff.mpr (mul_one _)
    have he₁ : IsIdempotentElem (⟨true, ⟨1⟩⟩ : S) :=
      StrongSemilattice.isIdempotentElem_iff.mpr (mul_one _)
    exact Bool.false_ne_true (congrArg StrongSemilattice.idx (htop he₀ he₁ trivial))

private theorem AddInverseSemigroup.exists_nontrivial_clifford_and_normal_witnesses :
    (AddInverseSemigroup.IsAddCliffordSemigroup ℤ ∧
      AddInverseSemigroup.IsNormalSubset {n : ℤ | Even n} ∧
      ¬ AddInverseSemigroup.IsNormalSubset ({0, 1} : Set ℤ)) ∧
    ¬ AddInverseSemigroup.IsAddCliffordSemigroup (Additive BicyclicMonoid) ∧
    ¬ AddInverseSemigroup.IsAddCliffordSemigroup (Additive (InverseSemigroup.PartialPerm ℕ)) := by
  refine ⟨⟨AddInverseSemigroup.isAddCliffordSemigroup_of_addGroup ℤ, ?_, fun hN ↦ ?_⟩,
    fun hB ↦ BicyclicMonoid.not_isCliffordSemigroup
      (AddInverseSemigroup.isAddCliffordSemigroup_additive_iff.mp hB),
    fun hP ↦ not_isCliffordSemigroup_partialPerm_nat
      (AddInverseSemigroup.isAddCliffordSemigroup_additive_iff.mp hP)⟩
  · refine ⟨fun e he ↦ ⟨0, by have := add_left_cancel (he.trans (add_zero e).symm); omega⟩,
      fun _ ⟨k, hk⟩ ↦ ⟨-k, by omega⟩, fun a b ⟨j, hj⟩ ⟨k, hk⟩ ↦ ?_,
      fun a b h ↦ by rwa [add_comm]⟩
    rw [add_neg_cancel, zero_add] at hk; exact ⟨j + k, by omega⟩
  · rcases Set.mem_insert_iff.mp (hN.2.1 (Or.inr rfl : (1 : ℤ) ∈ ({0, 1} : Set ℤ))) with h0 | h1
    · omega
    · rw [Set.mem_singleton_iff] at h1; omega
end NontrivialWitnesses
