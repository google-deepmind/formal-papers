module

public import PaperLib.Algebra.Order.LeftOrderable
public import Mathlib.GroupTheory.ResiduallyFinite
public import TauCeti.GroupTheory.CSA
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# Orderable, Indicable, and LEF Groups

This module develops left-orderable and bi-orderable groups via invariant linear orders and
positive cones, normal-quotient cone criteria, lexicographic bi-orderability and failure of
commutation transitivity for Heisenberg groups, indicable and locally indicable groups, the finite
residual and residually finite reflection, and groups locally embeddable into finite groups (LEF).

## Main declarations

- `Group.IsLeftOrderable`, `Group.IsBiOrderable`, `Group.LeftPositiveCone`, `Group.BiPositiveCone`,
  `Group.LeftPositiveCone.ofLinearOrder_toLinearOrder`,
  `Group.BiPositiveCone.ofLinearOrder_toLinearOrder`,
  `Group.isLeftOrderable_iff_nonempty_leftPositiveCone`,
  `Group.isBiOrderable_iff_nonempty_biPositiveCone`, `Group.IsLeftOrderable.pow_eq_one`,
  `Group.IsLeftOrderable.isMulTorsionFree`, `Group.IsBiOrderable.hasUniqueRoots`.
- `QuotientGroup.leftPositiveConeOfPreimage`, `QuotientGroup.isLeftOrderable_of_cone`,
  `QuotientGroup.biPositiveConeOfPreimage`, `QuotientGroup.isBiOrderable_of_cone`.
- `TauCeti.HeisenbergGroup.toLexTriple`, `TauCeti.HeisenbergGroup.isBiOrderable`,
  `TauCeti.HeisenbergGroup.not_isCommTransitive`,
  `TauCeti.HeisenbergGroup.zpow_of_mul_xy_eq_zero`,
  `TauCeti.HeisenbergGroup.closure_range_genFamily_int`.
- `Group.IsIndicable`, `Group.IsLocallyIndicable`, `Group.isLocallyIndicable_iff_fg_nontrivial`,
  `Group.IsLocallyIndicable.of_injective`, `Group.IsLocallyIndicable.prod`,
  `Group.IsLocallyIndicable.pow_eq_one`, `Group.IsLocallyIndicable.isMulTorsionFree`.
- `Group.finiteResidual`, `Group.mem_finiteResidual_iff`, `Group.finiteResidual_eq_bot_iff`,
  `Group.ResFinQuotient`, `Group.liftFiniteResidual`,
  `Group.existsUnique_monoidHom_comp_mk'_finiteResidual`,
  `Group.residuallyFinite_iff_forall_ne_one`,
  `Group.IsPartialMulHom`, `Group.IsLEF`, `Group.isLEF_iff_exists_isPartialMulHom`,
  `Group.ResiduallyFinite.isLEF`, `Group.IsLEF.pi`, `Group.commute_of_mul_eq_sq_mul_of_finite`,
  `Group.not_isLEF_of_mul_eq_sq_mul`, `Group.not_isLEF_perm_int_prod`,
  `Group.not_residuallyFinite_perm_int_prod`.

## References

* Juan Alonso, Cristóbal Rivas, *Free product of bi-orderable group is bi-orderable: A simple
  dynamical proof*, arXiv:2606.13838 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Group

/-- A left-positive cone in `G` is a subsemigroup `P ⊆ G` missing `1` partitioning `G \ {1}`. -/
@[ext]
structure LeftPositiveCone (G : Type*) [Group G] where
  /-- Underlying subset of strictly positive elements. -/
  carrier : Set G
  /-- Closure of the positive cone under group multiplication. -/
  mul_mem' : ∀ {a b : G}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Exclusion of the identity element from the positive cone. -/
  one_notMem' : (1 : G) ∉ carrier
  /-- Total trichotomy partitioning `G` into `{1}`, `carrier`, and `carrier⁻¹`. -/
  trichotomy' : ∀ x : G, x = 1 ∨ x ∈ carrier ∨ x⁻¹ ∈ carrier

namespace LeftPositiveCone

section ConeAPI

variable {G H : Type*} [Group G] [Group H]

/-- Membership coercion viewing a left-positive cone as a subset of `G`. -/
instance instSetLike : SetLike (LeftPositiveCone G) G where
  coe P := P.carrier
  coe_injective _ _ h := LeftPositiveCone.ext h

/-- A left-positive cone is closed under multiplication. -/
theorem mul_mem {P : LeftPositiveCone G} {a b : G} (ha : a ∈ P) (hb : b ∈ P) : a * b ∈ P :=
  P.mul_mem' ha hb

/-- The identity element does not belong to a left-positive cone. -/
@[simp] theorem one_notMem (P : LeftPositiveCone G) : (1 : G) ∉ P := P.one_notMem'

/-- Every element of `G` is either `1`, in `P`, or has its inverse in `P`. -/
theorem trichotomy (P : LeftPositiveCone G) (x : G) : x = 1 ∨ x ∈ P ∨ x⁻¹ ∈ P := P.trichotomy' x

/-- If `x` lies in a left-positive cone `P`, then `x⁻¹` does not lie in `P`. -/
theorem inv_notMem {P : LeftPositiveCone G} {x : G} (hx : x ∈ P) : x⁻¹ ∉ P :=
  fun hinv ↦ P.one_notMem (mul_inv_cancel x ▸ P.mul_mem hx hinv)

private lemma pow_mem {P : LeftPositiveCone G} {x : G} (hx : x ∈ P) {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ P := by
  induction n with
  | zero => exact (hn rfl).elim
  | succ k ih =>
    exact if hk : k = 0 then by simpa [hk] using hx else pow_succ x k ▸ P.mul_mem (ih hk) hx

/-- Left-invariant linear order on `G` induced by a left-positive cone `P`. -/
@[instance_reducible]
noncomputable def toLinearOrder (P : LeftPositiveCone G) : LinearOrder G where
  le a b := a = b ∨ a⁻¹ * b ∈ P
  lt a b := a⁻¹ * b ∈ P
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab; · exact hbc
    rcases hbc with rfl | hbc; · exact Or.inr hab
    exact Or.inr ((by group : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c)).symm ▸ P.mul_mem hab hbc)
  lt_iff_le_not_ge a b := by
    refine ⟨fun hab ↦ ⟨Or.inr hab, ?_⟩, fun ⟨h1, h2⟩ ↦ h1.resolve_left fun h ↦ h2 (Or.inl h.symm)⟩
    rintro (rfl | hba)
    · exact P.one_notMem (inv_mul_cancel b ▸ hab)
    · exact P.inv_notMem hab ((by group : b⁻¹ * a = (a⁻¹ * b)⁻¹) ▸ hba)
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab; · rfl
    rcases hba with rfl | hba; · rfl
    exact False.elim (P.inv_notMem hab ((by group : b⁻¹ * a = (a⁻¹ * b)⁻¹) ▸ hba))
  le_total a b := (P.trichotomy (a⁻¹ * b)).elim (fun h1 ↦ Or.inl (Or.inl (inv_mul_eq_one.mp h1)))
    fun h ↦ h.elim (fun hpos ↦ Or.inl (Or.inr hpos)) fun hneg ↦
      Or.inr (Or.inr ((by group : (a⁻¹ * b)⁻¹ = b⁻¹ * a) ▸ hneg))
  toDecidableLE := fun _ _ ↦ Classical.propDecidable _

/-- The linear order induced by a left-positive cone `P` is left-multiplication invariant. -/
theorem mulLeftMono_toLinearOrder (P : LeftPositiveCone G) :
    @MulLeftMono G _ P.toLinearOrder.toLE :=
  ⟨fun c a b hab ↦ hab.elim (fun h ↦ Or.inl (congrArg (c * ·) h)) fun hab' ↦
    Or.inr ((by group : a⁻¹ * b = (c * a)⁻¹ * (c * b)) ▸ hab')⟩

variable (G) in
/-- Left-positive cone `{x : G | 1 < x}` associated to a left-invariant linear order on `G`. -/
def ofLinearOrder [LinearOrder G] [MulLeftMono G] : LeftPositiveCone G where
  carrier := {x : G | 1 < x}
  mul_mem' {a b} ha hb := by
    have hle : a ≤ a * b := by simpa using (mul_le_mul_iff_left a).mpr hb.le
    exact ha.trans (lt_of_le_of_ne hle fun h ↦ hb.ne (mul_left_cancel ((mul_one a).trans h)))
  one_notMem' := lt_irrefl 1
  trichotomy' x := (lt_trichotomy 1 x).elim (fun hpos ↦ Or.inr (Or.inl hpos)) fun h ↦
    h.elim (fun heq ↦ Or.inl heq.symm) fun hneg ↦ Or.inr (Or.inr
      (lt_of_le_of_ne (Left.one_le_inv_iff.mpr hneg.le) fun h ↦ hneg.ne (inv_eq_one.mp h.symm)))

/-- Membership in `LeftPositiveCone.ofLinearOrder G` means `1 < x`. -/
@[simp, grind =] theorem mem_ofLinearOrder_iff [LinearOrder G] [MulLeftMono G] {x : G} :
    x ∈ ofLinearOrder G ↔ 1 < x := Iff.rfl

/-- Extracting the positive cone of `P.toLinearOrder` recovers `P`. -/
@[simp] theorem ofLinearOrder_toLinearOrder (P : LeftPositiveCone G) :
    @ofLinearOrder G _ P.toLinearOrder P.mulLeftMono_toLinearOrder = P :=
  SetLike.ext fun x ↦ ⟨fun hx ↦ by change (1 : G)⁻¹ * x ∈ P at hx; simpa using hx,
    fun hx ↦ by change (1 : G)⁻¹ * x ∈ P; simpa using hx⟩

/-- Inducing the linear order from `ofLinearOrder G` recovers the ambient linear order. -/
@[simp] theorem toLinearOrder_ofLinearOrder [inst : LinearOrder G] [MulLeftMono G] :
    (ofLinearOrder G).toLinearOrder = inst :=
  LinearOrder.ext_lt fun _ _ ↦ lt_inv_mul_iff_lt

/-- Pullback of a left-positive cone along an injective group homomorphism. -/
def comap (P : LeftPositiveCone H) (φ : G →* H) (hφ : Function.Injective φ) :
    LeftPositiveCone G where
  carrier := φ ⁻¹' P
  mul_mem' {a b} ha hb := by change φ (a * b) ∈ P; rw [map_mul]; exact P.mul_mem ha hb
  one_notMem' := by change φ 1 ∉ P; rw [map_one]; exact P.one_notMem
  trichotomy' x := (P.trichotomy (φ x)).elim (fun h1 ↦ Or.inl (hφ (h1.trans (map_one φ).symm)))
    fun h ↦ h.elim (fun hpos ↦ Or.inr (Or.inl hpos)) fun hneg ↦
      Or.inr (Or.inr (by change φ x⁻¹ ∈ P; rw [map_inv]; exact hneg))

/-- Membership in `P.comap φ hφ` means `φ x ∈ P`. -/
@[simp, grind =] theorem mem_comap_iff {P : LeftPositiveCone H} {φ : G →* H}
    {hφ : Function.Injective φ} {x : G} : x ∈ P.comap φ hφ ↔ φ x ∈ P := Iff.rfl

/-- Lexicographic left-positive cone on a binary direct product `G × H`. -/
def prodLex (P : LeftPositiveCone G) (Q : LeftPositiveCone H) : LeftPositiveCone (G × H) where
  carrier := {p : G × H | p.1 ∈ P ∨ (p.1 = 1 ∧ p.2 ∈ Q)}
  mul_mem' {a b} ha hb := by
    rcases ha with ha1 | ⟨ha1, ha2⟩ <;> rcases hb with hb1 | ⟨hb1, hb2⟩
    · exact Or.inl (P.mul_mem ha1 hb1)
    · exact Or.inl (by simpa [hb1] using ha1)
    · exact Or.inl (by simpa [ha1] using hb1)
    · exact Or.inr ⟨by simp [ha1, hb1], Q.mul_mem ha2 hb2⟩
  one_notMem' := by rintro (h1 | ⟨_, h2⟩); exacts [P.one_notMem h1, Q.one_notMem h2]
  trichotomy' p := (P.trichotomy p.1).elim
    (fun h1 ↦ (Q.trichotomy p.2).elim (fun h2 ↦ Or.inl (Prod.ext h1 h2)) fun h ↦
      h.elim (fun hp2 ↦ Or.inr (Or.inl (Or.inr ⟨h1, hp2⟩)))
        fun hp2inv ↦ Or.inr (Or.inr (Or.inr ⟨by simp [h1], hp2inv⟩)))
    fun h ↦ h.elim (fun hp1 ↦ Or.inr (Or.inl (Or.inl hp1)))
      fun hp1inv ↦ Or.inr (Or.inr (Or.inl hp1inv))

/-- Membership in `P.prodLex Q` holds iff `p.1 ∈ P` or `p.1 = 1 ∧ p.2 ∈ Q`. -/
@[simp, grind =] theorem mem_prodLex_iff {P : LeftPositiveCone G} {Q : LeftPositiveCone H}
    {p : G × H} : p ∈ P.prodLex Q ↔ p.1 ∈ P ∨ (p.1 = 1 ∧ p.2 ∈ Q) := Iff.rfl

end ConeAPI

end LeftPositiveCone

/-- A group is left-orderable if and only if it admits a left-positive cone. -/
theorem isLeftOrderable_iff_nonempty_leftPositiveCone {G : Type*} [Group G] :
    IsLeftOrderable G ↔ Nonempty (LeftPositiveCone G) :=
  isLeftOrderable_iff_exists_mulLeftMono.trans
    ⟨fun ⟨inst, hmono⟩ ↦ ⟨@LeftPositiveCone.ofLinearOrder G _ inst hmono⟩,
      fun ⟨P⟩ ↦ ⟨P.toLinearOrder, P.mulLeftMono_toLinearOrder⟩⟩

/-- A bi-positive cone in a group `G` is a conjugation-invariant left-positive cone. -/
@[ext]
structure BiPositiveCone (G : Type*) [Group G] extends LeftPositiveCone G where
  /-- Closure of the positive cone under conjugation by arbitrary group elements. -/
  conj_mem' : ∀ (g : G) {x : G}, x ∈ carrier → g * x * g⁻¹ ∈ carrier

/-- Forget conjugation invariance to view a bi-positive cone as a left-positive cone. -/
add_decl_doc BiPositiveCone.toLeftPositiveCone

namespace BiPositiveCone

section ConeAPI

variable {G H : Type*} [Group G] [Group H]

/-- Membership coercion viewing a bi-positive cone as a subset of `G`. -/
instance instSetLike : SetLike (BiPositiveCone G) G where
  coe B := B.carrier
  coe_injective _ _ h := BiPositiveCone.ext h

/-- Membership in `B.toLeftPositiveCone` coincides with membership in `B`. -/
@[simp, grind =] theorem mem_toLeftPositiveCone_iff {B : BiPositiveCone G} {x : G} :
    x ∈ B.toLeftPositiveCone ↔ x ∈ B := Iff.rfl

/-- A bi-positive cone is closed under conjugation `g * x * g⁻¹`. -/
theorem conj_mem {B : BiPositiveCone G} (g : G) {x : G} (hx : x ∈ B) : g * x * g⁻¹ ∈ B :=
  B.conj_mem' g hx

/-- A bi-positive cone is closed under inverse conjugation `g⁻¹ * x * g`. -/
theorem inv_conj_mem {B : BiPositiveCone G} (g : G) {x : G} (hx : x ∈ B) : g⁻¹ * x * g ∈ B := by
  simpa using B.conj_mem g⁻¹ hx

/-- The linear order induced by a bi-positive cone `B` is right-multiplication invariant. -/
theorem mulRightMono_toLinearOrder (B : BiPositiveCone G) :
    @MulRightMono G _ B.toLeftPositiveCone.toLinearOrder.toLE :=
  ⟨fun c a b hab ↦ hab.elim (fun h ↦ Or.inl (congrArg (· * c) h)) fun hab' ↦
    Or.inr (mem_toLeftPositiveCone_iff.mpr
      ((by group : c⁻¹ * (a⁻¹ * b) * c = (a * c)⁻¹ * (b * c)) ▸ B.inv_conj_mem c hab'))⟩

variable (G) in
/-- Bi-positive cone `{x : G | 1 < x}` associated to a bi-invariant linear order on `G`. -/
def ofLinearOrder [LinearOrder G] [MulLeftMono G] [MulRightMono G] : BiPositiveCone G where
  toLeftPositiveCone := LeftPositiveCone.ofLinearOrder G
  conj_mem' g {x} hx := by
    have h1 : g ≤ g * x := by simpa using (mul_le_mul_iff_left g).mpr hx.le
    have h2 : 1 ≤ g * x * g⁻¹ := by simpa using (mul_le_mul_iff_right g⁻¹).mpr h1
    exact lt_of_le_of_ne h2 fun h ↦ hx.ne <|
      calc (1 : G) = g⁻¹ * 1 * g := by group
        _ = g⁻¹ * (g * x * g⁻¹) * g := by rw [← h]
        _ = x := by group

/-- Membership in `BiPositiveCone.ofLinearOrder G` means `1 < x`. -/
@[simp, grind =] theorem mem_ofLinearOrder_iff [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    {x : G} : x ∈ ofLinearOrder G ↔ 1 < x := Iff.rfl

/-- Extracting the bi-positive cone of `B.toLinearOrder` recovers `B`. -/
@[simp] theorem ofLinearOrder_toLinearOrder (B : BiPositiveCone G) :
    @ofLinearOrder G _ B.toLinearOrder B.mulLeftMono_toLinearOrder
      B.mulRightMono_toLinearOrder = B :=
  BiPositiveCone.ext
    (congrArg LeftPositiveCone.carrier B.toLeftPositiveCone.ofLinearOrder_toLinearOrder)

/-- Inducing the linear order from `BiPositiveCone.ofLinearOrder G` recovers the ambient order. -/
@[simp] theorem toLinearOrder_ofLinearOrder [inst : LinearOrder G] [MulLeftMono G]
    [MulRightMono G] : (ofLinearOrder G).toLeftPositiveCone.toLinearOrder = inst :=
  LeftPositiveCone.toLinearOrder_ofLinearOrder

/-- Pullback of a bi-positive cone along an injective group homomorphism. -/
def comap (B : BiPositiveCone H) (φ : G →* H) (hφ : Function.Injective φ) : BiPositiveCone G where
  toLeftPositiveCone := B.toLeftPositiveCone.comap φ hφ
  conj_mem' g {x} hx := by
    change φ (g * x * g⁻¹) ∈ B; rw [map_mul, map_mul, map_inv]; exact B.conj_mem (φ g) hx

/-- Membership in `B.comap φ hφ` means `φ x ∈ B`. -/
@[simp, grind =] theorem mem_comap_iff {B : BiPositiveCone H} {φ : G →* H}
    {hφ : Function.Injective φ} {x : G} : x ∈ B.comap φ hφ ↔ φ x ∈ B := Iff.rfl

/-- Lexicographic bi-positive cone on a binary direct product `G × H`. -/
def prodLex (B₁ : BiPositiveCone G) (B₂ : BiPositiveCone H) : BiPositiveCone (G × H) where
  toLeftPositiveCone := B₁.toLeftPositiveCone.prodLex B₂.toLeftPositiveCone
  conj_mem' g {x} hx := hx.elim (fun h1 ↦ Or.inl (B₁.conj_mem g.1 h1))
    fun ⟨h1, h2⟩ ↦ Or.inr ⟨by simp [h1], B₂.conj_mem g.2 h2⟩

/-- Membership in `B₁.prodLex B₂` holds iff `p.1 ∈ B₁` or `p.1 = 1 ∧ p.2 ∈ B₂`. -/
@[simp, grind =] theorem mem_prodLex_iff {B₁ : BiPositiveCone G} {B₂ : BiPositiveCone H}
    {p : G × H} : p ∈ B₁.prodLex B₂ ↔ p.1 ∈ B₁ ∨ (p.1 = 1 ∧ p.2 ∈ B₂) := Iff.rfl

end ConeAPI

end BiPositiveCone

/-- A group is bi-orderable if and only if it admits a bi-positive cone. -/
theorem isBiOrderable_iff_nonempty_biPositiveCone {G : Type*} [Group G] :
    IsBiOrderable G ↔ Nonempty (BiPositiveCone G) :=
  isBiOrderable_iff_exists_mulMono.trans
    ⟨fun ⟨inst, hL, hR⟩ ↦ ⟨@BiPositiveCone.ofLinearOrder G _ inst hL hR⟩,
      fun ⟨B⟩ ↦ ⟨B.toLeftPositiveCone.toLinearOrder,
        B.toLeftPositiveCone.mulLeftMono_toLinearOrder, B.mulRightMono_toLinearOrder⟩⟩

end Group

namespace QuotientGroup

section QuotientCones

variable {F : Type*} [Group F] {N : Subgroup F} [N.Normal]

/-- Left-positive cone on `F ⧸ N` induced by a multiplicatively closed `Q ⊆ F` total outside `N`. -/
def leftPositiveConeOfPreimage (Q : Set F) (hQ_disj : ∀ r ∈ N, r ∉ Q)
    (hQ_mul : ∀ {u v : F}, u ∈ Q → v ∈ Q → u * v ∈ Q)
    (hQ_tot : ∀ u : F, u ∉ N → u ∈ Q ∨ u⁻¹ ∈ Q) : Group.LeftPositiveCone (F ⧸ N) where
  carrier := {x : F ⧸ N | ∃ u ∈ Q, (QuotientGroup.mk u : F ⧸ N) = x}
  mul_mem' := by rintro _ _ ⟨u, huQ, rfl⟩ ⟨v, hvQ, rfl⟩; exact ⟨u * v, hQ_mul huQ hvQ, rfl⟩
  one_notMem' := by rintro ⟨u, huQ, hu1⟩; exact hQ_disj u ((QuotientGroup.eq_one_iff u).mp hu1) huQ
  trichotomy' x := by
    by_cases hx : x = 1; · exact Or.inl hx
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    exact (hQ_tot u fun hu ↦ hx ((QuotientGroup.eq_one_iff u).mpr hu)).elim
      (fun huQ ↦ Or.inr (Or.inl ⟨u, huQ, rfl⟩)) fun huinvQ ↦ Or.inr (Or.inr ⟨u⁻¹, huinvQ, rfl⟩)

/-- Membership in `leftPositiveConeOfPreimage` holds iff `x` has a representative in `Q`. -/
@[simp, grind =] theorem mem_leftPositiveConeOfPreimage_iff {Q : Set F} {hQ_disj : ∀ r ∈ N, r ∉ Q}
    {hQ_mul : ∀ {u v : F}, u ∈ Q → v ∈ Q → u * v ∈ Q} {hQ_tot : ∀ u : F, u ∉ N → u ∈ Q ∨ u⁻¹ ∈ Q}
    {x : F ⧸ N} : x ∈ leftPositiveConeOfPreimage Q hQ_disj hQ_mul hQ_tot ↔
      ∃ u ∈ Q, (QuotientGroup.mk u : F ⧸ N) = x := Iff.rfl

/-- Left-orderability of `F ⧸ N` from a multiplicatively closed subset `Q ⊆ F` total outside `N`. -/
theorem isLeftOrderable_of_cone (Q : Set F) (hQ_disj : ∀ r ∈ N, r ∉ Q)
    (hQ_mul : ∀ {u v : F}, u ∈ Q → v ∈ Q → u * v ∈ Q)
    (hQ_tot : ∀ u : F, u ∉ N → u ∈ Q ∨ u⁻¹ ∈ Q) : Group.IsLeftOrderable (F ⧸ N) :=
  Group.isLeftOrderable_iff_nonempty_leftPositiveCone.mpr
    ⟨leftPositiveConeOfPreimage Q hQ_disj hQ_mul hQ_tot⟩

/-- Bi-positive cone on `F ⧸ N` induced by a conjugation-invariant `Q ⊆ F` total outside `N`. -/
def biPositiveConeOfPreimage (Q : Set F) (hQ_disj : ∀ r ∈ N, r ∉ Q)
    (hQ_mul : ∀ {u v : F}, u ∈ Q → v ∈ Q → u * v ∈ Q)
    (hQ_tot : ∀ u : F, u ∉ N → u ∈ Q ∨ u⁻¹ ∈ Q)
    (hQ_conj : ∀ (v : F) {u : F}, u ∈ Q → v * u * v⁻¹ ∈ Q) : Group.BiPositiveCone (F ⧸ N) where
  toLeftPositiveCone := leftPositiveConeOfPreimage Q hQ_disj hQ_mul hQ_tot
  conj_mem' g {x} hx := by
    rcases hx with ⟨u, huQ, rfl⟩
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨v * u * v⁻¹, hQ_conj v huQ, by simp⟩

/-- Membership in `biPositiveConeOfPreimage` holds iff `x` has a representative in `Q`. -/
@[simp, grind =] theorem mem_biPositiveConeOfPreimage_iff {Q : Set F} {hQ_disj : ∀ r ∈ N, r ∉ Q}
    {hQ_mul : ∀ {u v : F}, u ∈ Q → v ∈ Q → u * v ∈ Q} {hQ_tot : ∀ u : F, u ∉ N → u ∈ Q ∨ u⁻¹ ∈ Q}
    {hQ_conj : ∀ (v : F) {u : F}, u ∈ Q → v * u * v⁻¹ ∈ Q} {x : F ⧸ N} :
    x ∈ biPositiveConeOfPreimage Q hQ_disj hQ_mul hQ_tot hQ_conj ↔
      ∃ u ∈ Q, (QuotientGroup.mk u : F ⧸ N) = x := Iff.rfl

/-- Bi-orderability of `F ⧸ N` from a conjugation-invariant `Q ⊆ F` total outside `N`. -/
theorem isBiOrderable_of_cone (Q : Set F) (hQ_disj : ∀ r ∈ N, r ∉ Q)
    (hQ_mul : ∀ {u v : F}, u ∈ Q → v ∈ Q → u * v ∈ Q)
    (hQ_tot : ∀ u : F, u ∉ N → u ∈ Q ∨ u⁻¹ ∈ Q)
    (hQ_conj : ∀ (v : F) {u : F}, u ∈ Q → v * u * v⁻¹ ∈ Q) : Group.IsBiOrderable (F ⧸ N) :=
  Group.isBiOrderable_iff_nonempty_biPositiveCone.mpr
    ⟨biPositiveConeOfPreimage Q hQ_disj hQ_mul hQ_tot hQ_conj⟩

end QuotientCones

end QuotientGroup

namespace Group

section OrderableProperties

variable {G H : Type*} [Group G] [Group H]

private lemma isMulTorsionFree_of_pow_eq_one (h : ∀ {n : ℕ}, n ≠ 0 → ∀ {x : G}, x ^ n = 1 → x = 1) :
    IsMulTorsionFree G where
  eq_of_pow_eq_pow_of_commute _ hn _ _ hab hpow :=
    mul_inv_eq_one.mp <| h hn <| by rw [hab.inv_right.mul_pow, inv_pow, hpow, mul_inv_cancel]

/-- In a left-orderable group, `x ^ n = 1` for `n ≠ 0` implies `x = 1`. -/
theorem IsLeftOrderable.pow_eq_one (hG : IsLeftOrderable G) {n : ℕ} (hn : n ≠ 0) {x : G}
    (hx : x ^ n = 1) : x = 1 := by
  obtain ⟨P⟩ := isLeftOrderable_iff_nonempty_leftPositiveCone.mp hG
  rcases P.trichotomy x with rfl | hpos | hneg; · rfl
  · exact False.elim (P.one_notMem (hx ▸ P.pow_mem hpos hn))
  · exact False.elim (P.one_notMem ((by rw [inv_pow, hx, inv_one] : x⁻¹ ^ n = 1) ▸
      P.pow_mem hneg hn))

private lemma inv_pow_mul_pow_mem_biPositiveCone {B : BiPositiveCone G} {a b : G}
    (hab : a⁻¹ * b ∈ B) {n : ℕ} (hn : n ≠ 0) : (a ^ n)⁻¹ * b ^ n ∈ B := by
  induction n with
  | zero => exact (hn rfl).elim
  | succ k ih =>
    by_cases hk : k = 0; · simpa [hk] using hab
    have heq : (a ^ (k + 1))⁻¹ * b ^ (k + 1) = (a⁻¹ * b) * (b⁻¹ * ((a ^ k)⁻¹ * b ^ k) * b) := by
      rw [pow_succ, pow_succ]; group
    exact heq ▸ BiPositiveCone.mem_toLeftPositiveCone_iff.mp
      (B.toLeftPositiveCone.mul_mem hab (B.inv_conj_mem b (ih hk)))

/-- Every bi-orderable group has unique roots (`HasUniqueRoots`). -/
theorem IsBiOrderable.hasUniqueRoots (hG : IsBiOrderable G) : HasUniqueRoots G where
  pow_left_injective n hn a b hpow := by
    dsimp only at hpow
    obtain ⟨B⟩ := isBiOrderable_iff_nonempty_biPositiveCone.mp hG
    rcases B.toLeftPositiveCone.trichotomy (a⁻¹ * b) with h1 | hpos | hneg
    · exact inv_mul_eq_one.mp h1
    · exact False.elim (B.toLeftPositiveCone.one_notMem
        ((by rw [hpow, inv_mul_cancel] : (a ^ n)⁻¹ * b ^ n = 1) ▸
          inv_pow_mul_pow_mem_biPositiveCone hpos hn))
    · have hba : b⁻¹ * a ∈ B := BiPositiveCone.mem_toLeftPositiveCone_iff.mp
        ((by group : (a⁻¹ * b)⁻¹ = b⁻¹ * a) ▸ hneg)
      exact False.elim (B.toLeftPositiveCone.one_notMem
        ((by rw [hpow, inv_mul_cancel] : (b ^ n)⁻¹ * a ^ n = 1) ▸
          inv_pow_mul_pow_mem_biPositiveCone hba hn))

/-- Every bi-orderable group is torsion-free (`IsMulTorsionFree`). -/
theorem IsBiOrderable.isMulTorsionFree (hG : IsBiOrderable G) : IsMulTorsionFree G :=
  hG.isLeftOrderable.isMulTorsionFree

/-- Every subsingleton group is bi-orderable. -/
theorem isBiOrderable_of_subsingleton [Subsingleton G] : IsBiOrderable G :=
  isBiOrderable_iff_nonempty_biPositiveCone.mpr
    ⟨⟨⟨∅, False.elim, Set.notMem_empty 1, fun x ↦ Or.inl (Subsingleton.elim x 1)⟩,
      fun _ _ ↦ False.elim⟩⟩

/-- Every subsingleton group is left-orderable. -/
theorem isLeftOrderable_of_subsingleton [Subsingleton G] : IsLeftOrderable G :=
  isBiOrderable_of_subsingleton.isLeftOrderable

end OrderableProperties

/-- The cyclic group of order `2` (`Multiplicative (ZMod 2)`) is not left-orderable. -/
theorem not_isLeftOrderable_multiplicative_zmod_two :
    ¬ IsLeftOrderable (Multiplicative (ZMod 2)) := fun h ↦
  (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) <|
    h.pow_eq_one (by decide : (2 : ℕ) ≠ 0) (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1)

/-- The cyclic group of order `2` (`Multiplicative (ZMod 2)`) is not bi-orderable. -/
theorem not_isBiOrderable_multiplicative_zmod_two : ¬ IsBiOrderable (Multiplicative (ZMod 2)) :=
  fun h ↦ not_isLeftOrderable_multiplicative_zmod_two h.isLeftOrderable

end Group

namespace TauCeti.HeisenbergGroup

/-- Embedding of `HeisenbergGroup R` into `Lex (R × Lex (R × R))`. -/
def toLexTriple {R : Type*} (a : HeisenbergGroup R) : Lex (R × Lex (R × R)) :=
  toLex (a.x, toLex (a.y, a.z))

/-- Evaluating `HeisenbergGroup.toLexTriple` unpacks the coordinates `(a.x, (a.y, a.z))`. -/
@[simp, grind =] theorem toLexTriple_apply {R : Type*} (a : HeisenbergGroup R) :
    a.toLexTriple = toLex (a.x, toLex (a.y, a.z)) := (rfl)

/-- The coordinate map `toLexTriple` on `HeisenbergGroup R` is injective. -/
theorem toLexTriple_injective {R : Type*} :
    Function.Injective (toLexTriple : HeisenbergGroup R → _) := fun _ _ h ↦
  let h1 := congrArg ofLex h
  let h2 := congrArg ofLex (congrArg Prod.snd h1)
  HeisenbergGroup.ext (congrArg Prod.fst h1) (congrArg Prod.fst h2) (congrArg Prod.snd h2)

/-- Over any strictly ordered ring `R`, `HeisenbergGroup R` is lexicographically bi-orderable. -/
theorem isBiOrderable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    Group.IsBiOrderable (HeisenbergGroup R) := by
  let instLO : LinearOrder (HeisenbergGroup R) :=
    LinearOrder.lift' toLexTriple toLexTriple_injective
  refine Group.isBiOrderable_iff_exists_mulMono.mpr ⟨instLO, ⟨fun c a b hab ↦ ?_⟩,
    ⟨fun c a b hab ↦ ?_⟩⟩
  · change (c * a).toLexTriple ≤ (c * b).toLexTriple
    change a.toLexTriple ≤ b.toLexTriple at hab
    simp only [toLexTriple_apply, Prod.Lex.toLex_le_toLex, mul_x, mul_y, mul_z] at hab ⊢
    rcases hab with hx | ⟨hx, hy | ⟨hy, hz⟩⟩
    · exact Or.inl ((add_lt_add_iff_left c.x).mpr hx)
    · exact Or.inr ⟨congrArg (c.x + ·) hx, Or.inl ((add_lt_add_iff_left c.y).mpr hy)⟩
    · exact Or.inr ⟨congrArg (c.x + ·) hx, Or.inr ⟨congrArg (c.y + ·) hy,
        hy ▸ add_le_add_left (add_le_add_right hz c.z) (c.x * b.y)⟩⟩
  · change (a * c).toLexTriple ≤ (b * c).toLexTriple
    change a.toLexTriple ≤ b.toLexTriple at hab
    simp only [toLexTriple_apply, Prod.Lex.toLex_le_toLex, mul_x, mul_y, mul_z] at hab ⊢
    rcases hab with hx | ⟨hx, hy | ⟨hy, hz⟩⟩
    · exact Or.inl ((add_lt_add_iff_right c.x).mpr hx)
    · exact Or.inr ⟨congrArg (· + c.x) hx, Or.inl ((add_lt_add_iff_right c.y).mpr hy)⟩
    · exact Or.inr ⟨congrArg (· + c.x) hx, Or.inr ⟨congrArg (· + c.y) hy,
        hx ▸ add_le_add_left (add_le_add_left hz c.z) (b.x * c.y)⟩⟩

section Generators

variable {R : Type*} [Ring R]

/-- First standard generator `(1, 0, 0)` of `HeisenbergGroup R`. -/
def genX : HeisenbergGroup R := ⟨1, 0, 0⟩

/-- Second standard generator `(0, 1, 0)` of `HeisenbergGroup R`. -/
def genY : HeisenbergGroup R := ⟨0, 1, 0⟩

/-- Central commutator generator `(0, 0, 1)` of `HeisenbergGroup R`. -/
def genZ : HeisenbergGroup R := ⟨0, 0, 1⟩

/-- The `x`-coordinate of `HeisenbergGroup.genX` is `1`. -/
@[simp, grind =] theorem genX_x : (genX : HeisenbergGroup R).x = 1 := (rfl)

/-- The `y`-coordinate of `HeisenbergGroup.genX` is `0`. -/
@[simp, grind =] theorem genX_y : (genX : HeisenbergGroup R).y = 0 := (rfl)

/-- The `z`-coordinate of `HeisenbergGroup.genX` is `0`. -/
@[simp, grind =] theorem genX_z : (genX : HeisenbergGroup R).z = 0 := (rfl)

/-- The `x`-coordinate of `HeisenbergGroup.genY` is `0`. -/
@[simp, grind =] theorem genY_x : (genY : HeisenbergGroup R).x = 0 := (rfl)

/-- The `y`-coordinate of `HeisenbergGroup.genY` is `1`. -/
@[simp, grind =] theorem genY_y : (genY : HeisenbergGroup R).y = 1 := (rfl)

/-- The `z`-coordinate of `HeisenbergGroup.genY` is `0`. -/
@[simp, grind =] theorem genY_z : (genY : HeisenbergGroup R).z = 0 := (rfl)

/-- The `x`-coordinate of `HeisenbergGroup.genZ` is `0`. -/
@[simp, grind =] theorem genZ_x : (genZ : HeisenbergGroup R).x = 0 := (rfl)

/-- The `y`-coordinate of `HeisenbergGroup.genZ` is `0`. -/
@[simp, grind =] theorem genZ_y : (genZ : HeisenbergGroup R).y = 0 := (rfl)

/-- The `z`-coordinate of `HeisenbergGroup.genZ` is `1`. -/
@[simp, grind =] theorem genZ_z : (genZ : HeisenbergGroup R).z = 1 := (rfl)

/-- Over a nontrivial ring `R`, `HeisenbergGroup R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (HeisenbergGroup R) :=
  ⟨⟨genZ, 1, fun h ↦ one_ne_zero (by simpa using congrArg HeisenbergGroup.z h : (1 : R) = 0)⟩⟩

/-- Over any nontrivial ring `R`, `HeisenbergGroup R` is not commutative-transitive. -/
theorem not_isCommTransitive [Nontrivial R] : ¬ Group.IsCommTransitive (HeisenbergGroup R) := by
  intro h
  rw [Group.isCommTransitive_iff] at h
  have hz : (genZ : HeisenbergGroup R) ≠ 1 :=
    fun heq ↦ one_ne_zero (by simpa using congrArg HeisenbergGroup.z heq : (1 : R) = 0)
  have hXZ : Commute (genX : HeisenbergGroup R) genZ := by rw [commute_iff_eq]; ext <;> simp
  have hZY : Commute (genZ : HeisenbergGroup R) genY := by rw [commute_iff_eq]; ext <;> simp
  exact one_ne_zero (by simpa using congrArg HeisenbergGroup.z (h genX genZ genY hz hXZ hZY).eq :
    (1 : R) = 0)

/-- Standard `n`-element family in `HeisenbergGroup R` sending `0 ↦ genX`, `1 ↦ genY`, else `1`. -/
def genFamily (n : ℕ) (i : Fin n) : HeisenbergGroup R :=
  if i.val = 0 then genX else if i.val = 1 then genY else 1

/-- `HeisenbergGroup.genFamily n i` equals `genX` at `0`, `genY` at `1`, and `1` otherwise. -/
@[simp, grind =] theorem genFamily_apply (n : ℕ) (i : Fin n) :
    (genFamily n i : HeisenbergGroup R) =
      if i.val = 0 then genX else if i.val = 1 then genY else 1 := (rfl)

end Generators

/-- Integer power formula for an element of `HeisenbergGroup R` with `g.x * g.y = 0`. -/
theorem zpow_of_mul_xy_eq_zero {R : Type*} [Ring R] {g : HeisenbergGroup R}
    (hg : g.x * g.y = 0) (m : ℤ) :
    g ^ m = ⟨m • g.x, m • g.y, m • g.z⟩ := by
  induction m using Int.induction_on with
  | zero => ext <;> simp
  | succ k ih =>
    rw [zpow_add_one, ih]
    ext <;> simp only [mul_x, mul_y, mul_z, smul_mul_assoc, hg, smul_zero, add_zero, add_zsmul,
      one_zsmul]
  | pred k ih =>
    rw [zpow_sub_one, ih]
    ext <;> simp only [mul_x, mul_y, mul_z, inv_x, inv_y, inv_z, mul_neg, smul_mul_assoc, hg,
      smul_zero, neg_zero, add_zero, sub_zsmul, one_zsmul, ← sub_eq_add_neg]

/-- For `n ≥ 2`, the standard family `genFamily n` generates `HeisenbergGroup ℤ`. -/
theorem closure_range_genFamily_int {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure (Set.range (genFamily n : Fin n → HeisenbergGroup ℤ)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  let S := Subgroup.closure (Set.range (genFamily n : Fin n → HeisenbergGroup ℤ))
  have hX : (genX : HeisenbergGroup ℤ) ∈ S := Subgroup.subset_closure ⟨⟨0, by omega⟩, by simp⟩
  have hY : (genY : HeisenbergGroup ℤ) ∈ S := Subgroup.subset_closure ⟨⟨1, by omega⟩, by simp⟩
  have hZ : (genZ : HeisenbergGroup ℤ) ∈ S :=
    (by ext <;> simp : (genZ : HeisenbergGroup ℤ) = genX * genY * genX⁻¹ * genY⁻¹) ▸
      S.mul_mem (S.mul_mem (S.mul_mem hX hY) (S.inv_mem hX)) (S.inv_mem hY)
  have hg_eq : (genX : HeisenbergGroup ℤ) ^ g.x * genY ^ g.y * genZ ^ (g.z - g.x * g.y) = g := by
    rw [zpow_of_mul_xy_eq_zero (by simp), zpow_of_mul_xy_eq_zero (by simp),
      zpow_of_mul_xy_eq_zero (by simp)]
    ext <;> simp
  exact hg_eq ▸ S.mul_mem (S.mul_mem (S.zpow_mem hX g.x) (S.zpow_mem hY g.y))
    (S.zpow_mem hZ (g.z - g.x * g.y))

end TauCeti.HeisenbergGroup

namespace Group

section Indicable

variable {G H : Type*} [Group G] [Group H]

/-- Characterization of `Group.IsLocallyIndicable` using `Group.FG K` and `Nontrivial K`. -/
theorem isLocallyIndicable_iff_fg_nontrivial :
    IsLocallyIndicable G ↔ ∀ K : Subgroup G, Group.FG K → Nontrivial K → IsIndicable K :=
  forall_congr' fun K ↦ by rw [Group.fg_iff_subgroup_fg, Subgroup.nontrivial_iff_ne_bot]

private lemma subgroup_fg_map {K : Subgroup G} (hFG : K.FG) (φ : G →* H) : (K.map φ).FG := by
  have : IsMulFG K := hFG
  exact IsMulFG.of_surjective (φ.subgroupMap K) (MonoidHom.subgroupMap_surjective φ K)

/-- Local indicability is preserved under injective group homomorphisms. -/
theorem IsLocallyIndicable.of_injective (hH : IsLocallyIndicable H) (φ : G →* H)
    (hφ : Function.Injective φ) : IsLocallyIndicable G := by
  intro K hFG hne
  obtain ⟨⟨x, hxK⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hne_map : K.map φ ≠ ⊥ := Subgroup.ne_bot_iff_exists_ne_one.mpr
    ⟨⟨φ x, Subgroup.mem_map_of_mem φ hxK⟩, fun heq ↦
      hx1 (Subtype.ext (hφ (by simpa using congrArg Subtype.val heq)))⟩
  obtain ⟨ψ, hψ⟩ := hH (K.map φ) (subgroup_fg_map hFG φ) hne_map
  exact ⟨ψ.comp (φ.subgroupMap K), hψ.comp (MonoidHom.subgroupMap_surjective φ K)⟩

/-- Local indicability is invariant under multiplicative group isomorphisms. -/
theorem _root_.MulEquiv.isLocallyIndicable_iff (e : G ≃* H) :
    Group.IsLocallyIndicable G ↔ Group.IsLocallyIndicable H :=
  ⟨fun hG ↦ hG.of_injective e.symm.toMonoidHom e.symm.injective,
    fun hH ↦ hH.of_injective e.toMonoidHom e.injective⟩

/-- Local indicability is closed under binary direct products. -/
theorem IsLocallyIndicable.prod (hG : IsLocallyIndicable G) (hH : IsLocallyIndicable H) :
    IsLocallyIndicable (G × H) := by
  intro K hFG hne
  by_cases hfst : K.map (MonoidHom.fst G H) ≠ ⊥
  · obtain ⟨φ, hφ⟩ := hG _ (subgroup_fg_map hFG _) hfst
    exact ⟨φ.comp ((MonoidHom.fst G H).subgroupMap K),
      hφ.comp (MonoidHom.subgroupMap_surjective _ _)⟩
  · push Not at hfst
    have hinj : Function.Injective ((MonoidHom.snd G H).subgroupMap K) := fun x y hxy ↦ by
      ext
      · have hx : x.val.1 ∈ K.map (MonoidHom.fst G H) := ⟨x.val, x.property, rfl⟩
        have hy : y.val.1 ∈ K.map (MonoidHom.fst G H) := ⟨y.val, y.property, rfl⟩
        rw [hfst, Subgroup.mem_bot] at hx hy; exact hx.trans hy.symm
      · exact congrArg Subtype.val hxy
    have hne_snd : K.map (MonoidHom.snd G H) ≠ ⊥ := by
      rw [← Subgroup.nontrivial_iff_ne_bot] at hne ⊢; exact hinj.nontrivial
    obtain ⟨φ, hφ⟩ := hH _ (subgroup_fg_map hFG _) hne_snd
    exact ⟨φ.comp ((MonoidHom.snd G H).subgroupMap K),
      hφ.comp (MonoidHom.subgroupMap_surjective _ _)⟩

/-- In a locally indicable group, `x ^ n = 1` for `n ≠ 0` implies `x = 1`. -/
theorem IsLocallyIndicable.pow_eq_one (hG : IsLocallyIndicable G) {n : ℕ} (hn : n ≠ 0) {x : G}
    (hx : x ^ n = 1) : x = 1 := by
  by_contra hx1
  let K : Subgroup G := Subgroup.zpowers x
  have hFG : K.FG := (Subgroup.fg_iff K).mpr
    ⟨{x}, (Subgroup.zpowers_eq_closure x).symm, Set.finite_singleton x⟩
  have hne : K ≠ ⊥ := Subgroup.ne_bot_iff_exists_ne_one.mpr
    ⟨⟨x, Subgroup.mem_zpowers x⟩, fun h ↦ hx1 (congrArg Subtype.val h)⟩
  obtain ⟨φ, hφ⟩ := hG K hFG hne
  let gen : K := ⟨x, Subgroup.mem_zpowers x⟩
  have hgp : gen ^ n = 1 := Subtype.ext (by simpa [gen] using hx)
  have hφ_gen : φ gen = 1 :=
    isLeftOrderable_multiplicative_int.pow_eq_one hn (by rw [← map_pow, hgp, map_one])
  obtain ⟨y, hy⟩ := hφ (Multiplicative.ofAdd 1)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp y.property
  have hyeq : y = gen ^ m := Subtype.ext (by simpa [gen] using hm.symm)
  rw [hyeq, map_zpow, hφ_gen, one_zpow] at hy
  exact (by decide : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd 1) hy

/-- Every locally indicable group is torsion-free (`IsMulTorsionFree`). -/
theorem IsLocallyIndicable.isMulTorsionFree (hG : IsLocallyIndicable G) : IsMulTorsionFree G :=
  isMulTorsionFree_of_pow_eq_one hG.pow_eq_one

/-- Every subsingleton group is locally indicable. -/
theorem isLocallyIndicable_of_subsingleton [Subsingleton G] : IsLocallyIndicable G :=
  fun K _ hne ↦ False.elim (hne ((Subgroup.eq_bot_iff_forall K).mpr fun x _ ↦
    Subsingleton.elim x 1))

end Indicable

/-- The cyclic group of order `2` (`Multiplicative (ZMod 2)`) is not indicable. -/
theorem not_isIndicable_multiplicative_zmod_two : ¬ IsIndicable (Multiplicative (ZMod 2)) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨x, hx⟩ := hφ (Multiplicative.ofAdd 1)
  rcases Multiplicative.ofAdd.surjective x with ⟨z, rfl⟩
  have hx2 : (Multiplicative.ofAdd z) ^ 2 = 1 := match z with | 0 => rfl | 1 => rfl
  exact (by decide : (Multiplicative.ofAdd (1 : ℤ)) ^ 2 ≠ 1) (by rw [← hx, ← map_pow, hx2, map_one])

/-- The cyclic group of order `2` (`Multiplicative (ZMod 2)`) is not locally indicable. -/
theorem not_isLocallyIndicable_multiplicative_zmod_two :
    ¬ IsLocallyIndicable (Multiplicative (ZMod 2)) := fun h ↦
  (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) <|
    h.pow_eq_one (by decide : (2 : ℕ) ≠ 0) (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1)

section FiniteResidual

universe u

/-- The finite residual of `G` is the intersection of all finite-index normal subgroups of `G`. -/
def finiteResidual (G : Type*) [Group G] : Subgroup G :=
  ⨅ H : FiniteIndexNormalSubgroup G, H.toSubgroup

/-- Explicit infimum formula for `Group.finiteResidual`. -/
theorem finiteResidual_def (G : Type*) [Group G] :
    finiteResidual G = ⨅ H : FiniteIndexNormalSubgroup G, H.toSubgroup := (rfl)

/-- The finite residual of any group `G` is a normal subgroup. -/
instance instNormalFiniteResidual (G : Type*) [Group G] : (finiteResidual G).Normal :=
  Subgroup.normal_iInf_normal fun H ↦ H.isNormal'

/-- Membership in `finiteResidual G` means triviality under all homomorphisms to finite groups. -/
theorem mem_finiteResidual_iff {G : Type u} [Group G] {g : G} :
    g ∈ finiteResidual G ↔ ∀ (H : Type u) [Group H] [Finite H] (φ : G →* H), φ g = 1 := by
  rw [finiteResidual_def, Subgroup.mem_iInf]
  refine ⟨fun hg H _ _ φ ↦ ?_, fun h K ↦
    (QuotientGroup.eq_one_iff g).mp (h (G ⧸ K.toSubgroup) (QuotientGroup.mk' K.toSubgroup))⟩
  have : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
  exact hg (.ofSubgroup φ.ker)

/-- Characterization of `finiteResidual G` quantifying over `Fintype` target groups. -/
theorem mem_finiteResidual_iff_fintype {G : Type u} [Group G] {g : G} :
    g ∈ finiteResidual G ↔ ∀ (H : Type u) [Group H] [Fintype H] (φ : G →* H), φ g = 1 :=
  mem_finiteResidual_iff.trans ⟨fun h H _ _ φ ↦ h H φ, fun h H _ _ φ ↦
    have : Fintype H := Fintype.ofFinite H; h H φ⟩

/-- The finite residual of `G` is trivial if and only if `G` is residually finite. -/
@[simp, grind =] theorem finiteResidual_eq_bot_iff {G : Type*} [Group G] :
    finiteResidual G = ⊥ ↔ Group.ResiduallyFinite G := residuallyFinite_def.symm

/-- Universal residually finite quotient `G ⧸ finiteResidual G` of a group `G`. -/
abbrev ResFinQuotient (G : Type u) [Group G] : Type u := G ⧸ finiteResidual G

/-- Universal descent of a homomorphism `φ : G →* Q` into a finite group `Q` through
`ResFinQuotient G`. -/
def liftFiniteResidual {G Q : Type*} [Group G] [Group Q] [Finite Q] (φ : G →* Q) :
    ResFinQuotient G →* Q :=
  have : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
  QuotientGroup.lift (finiteResidual G) φ
    (iInf_le (fun H : FiniteIndexNormalSubgroup G ↦ H.toSubgroup) (.ofSubgroup φ.ker))

/-- On a coset `QuotientGroup.mk g`, `liftFiniteResidual φ` evaluates `φ g`. -/
@[simp, grind =] theorem liftFiniteResidual_mk {G Q : Type*} [Group G] [Group Q] [Finite Q]
    (φ : G →* Q) (g : G) : liftFiniteResidual φ (QuotientGroup.mk g) = φ g := (rfl)

/-- Composing `liftFiniteResidual φ` with `QuotientGroup.mk' (finiteResidual G)` recovers `φ`. -/
@[simp, grind =] theorem liftFiniteResidual_comp_mk' {G Q : Type*} [Group G] [Group Q] [Finite Q]
    (φ : G →* Q) : (liftFiniteResidual φ).comp (QuotientGroup.mk' (finiteResidual G)) = φ :=
  MonoidHom.ext (liftFiniteResidual_mk φ)

/-- Universal property of `ResFinQuotient G`: every homomorphism `φ : G →* Q` to a finite group
factors uniquely through `QuotientGroup.mk' (finiteResidual G)`. -/
theorem existsUnique_monoidHom_comp_mk'_finiteResidual {G Q : Type*} [Group G] [Group Q]
    [Finite Q] (φ : G →* Q) :
    ∃! ψ : ResFinQuotient G →* Q, ψ.comp (QuotientGroup.mk' (finiteResidual G)) = φ := by
  refine ⟨liftFiniteResidual φ, liftFiniteResidual_comp_mk' φ, fun ψ hψ ↦ ?_⟩
  ext g
  simpa using DFunLike.congr_fun hψ g

/-- The residually finite reflection `ResFinQuotient G` of any group `G` is residually finite. -/
instance instResiduallyFiniteResFinQuotient (G : Type*) [Group G] :
    ResiduallyFinite (ResFinQuotient G) := by
  rw [residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_iInf.mpr fun K ↦ ?_)
  have hle : finiteResidual G ≤ K.toSubgroup := iInf_le _ K
  let π : ResFinQuotient G →* G ⧸ K.toSubgroup :=
    QuotientGroup.map (finiteResidual G) K.toSubgroup (MonoidHom.id G) (by simpa using hle)
  have : π.ker.FiniteIndex := Subgroup.finiteIndex_ker π
  have hmem : (QuotientGroup.mk g : ResFinQuotient G) ∈ π.ker := hx (.ofSubgroup π.ker)
  rwa [MonoidHom.mem_ker, QuotientGroup.map_mk, MonoidHom.id_apply, QuotientGroup.eq_one_iff]
    at hmem

/-- A group `G` is residually finite if and only if every non-identity element `g ≠ 1` survives
under some homomorphism into a finite group in the same universe. -/
theorem residuallyFinite_iff_forall_ne_one {G : Type u} [Group G] :
    ResiduallyFinite G ↔
      ∀ g : G, g ≠ 1 → ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (φ : G →* Q), φ g ≠ 1 := by
  refine ⟨fun hRF g hg ↦ ?_, residuallyFinite_of_forall_exists_finite_monoidHom⟩
  have hnot : g ∉ finiteResidual G := by simp [finiteResidual_eq_bot_iff.mpr hRF, hg]
  rw [mem_finiteResidual_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨Q, hGr, hFin, φ, hne⟩
  exact ⟨Q, hGr, hFin, φ, hne⟩

end FiniteResidual

/-- Partial multiplication homomorphism on `F ⊆ G` preserving products inside `F`. -/
def IsPartialMulHom {G H : Type*} [Mul G] [Mul H] (F : Set G) (f : G → H) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x * y ∈ F → f (x * y) = f x * f y

/-- Simp unfolding of `Group.IsPartialMulHom`. -/
@[simp, grind =] theorem isPartialMulHom_iff {G H : Type*} [Mul G] [Mul H] {F : Set G} {f : G → H} :
    IsPartialMulHom F f ↔ ∀ x ∈ F, ∀ y ∈ F, x * y ∈ F → f (x * y) = f x * f y := Iff.rfl

/-- Active nontrivial witness for `Group.IsPartialMulHom` with non-identity elements. -/
theorem exists_isPartialMulHom_nontrivial :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (F : Set G) (x y : G)
      (_ : x ∈ F) (_ : y ∈ F) (_ : x * y ∈ F) (_ : x ≠ 1) (f : G → G), IsPartialMulHom F f :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, Set.univ, Multiplicative.ofAdd 1,
    Multiplicative.ofAdd 1, trivial, trivial, trivial, by decide, id, fun _ _ _ _ _ ↦ rfl⟩

/-- Nontrivial witness refuting `Group.IsPartialMulHom`. -/
theorem exists_not_isPartialMulHom_nontrivial :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (F : Set G) (f : G → G),
      ¬ IsPartialMulHom F f :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, Set.univ,
    fun _ ↦ Multiplicative.ofAdd 1, fun h ↦
      (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠
        Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) (h 1 trivial 1 trivial trivial)⟩

section LEF

universe u

variable {G H : Type u} [Group G] [Group H]

variable (G) in
/-- A group `G` is LEF if every finite subset embeds multiplicatively into a finite group. -/
def IsLEF : Prop :=
  ∀ F : Finset G, ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (φ : G → Q),
    Set.InjOn φ (F : Set G) ∧ ∀ x ∈ F, ∀ y ∈ F, φ (x * y) = φ x * φ y

/-- Simp unfolding of `Group.IsLEF`. -/
@[simp, grind =] theorem isLEF_iff :
    IsLEF G ↔ ∀ F : Finset G, ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (φ : G → Q),
      Set.InjOn φ (F : Set G) ∧ ∀ x ∈ F, ∀ y ∈ F, φ (x * y) = φ x * φ y := Iff.rfl

/-- Characterization of `Group.IsLEF` quantifying over `Fintype` target groups. -/
theorem isLEF_iff_fintype :
    IsLEF G ↔ ∀ F : Finset G, ∃ (Q : Type u) (_ : Group Q) (_ : Fintype Q) (φ : G → Q),
      Set.InjOn φ (F : Set G) ∧ ∀ x ∈ F, ∀ y ∈ F, φ (x * y) = φ x * φ y :=
  ⟨fun h F ↦ let ⟨Q, hGr, hFin, φ, hinj, hmul⟩ := h F
    ⟨Q, hGr, @Fintype.ofFinite Q hFin, φ, hinj, hmul⟩,
   fun h F ↦ let ⟨Q, hGr, hFin, φ, hinj, hmul⟩ := h F
    ⟨Q, hGr, @Finite.of_fintype Q hFin, φ, hinj, hmul⟩⟩

/-- Equivalence between `Group.IsLEF` and injective partial multiplication homomorphisms. -/
theorem isLEF_iff_exists_isPartialMulHom :
    IsLEF G ↔ ∀ F : Finset G, ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (f : G → Q),
      Set.InjOn f (F : Set G) ∧ IsPartialMulHom (F : Set G) f := by
  classical
  refine ⟨fun hG F ↦ let ⟨Q, hGr, hFin, φ, hinj, hmul⟩ := hG F
    ⟨Q, hGr, hFin, φ, hinj, fun x hx y hy _ ↦ hmul x hx y hy⟩, fun hG F ↦ ?_⟩
  let F' : Finset G := F ∪ (F ×ˢ F).image (fun p ↦ p.1 * p.2)
  obtain ⟨Q, hGr, hFin, f, hinj, hpart⟩ := hG F'
  have hsub : (F : Set G) ⊆ F' := fun _ hz ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ hz)
  refine ⟨Q, hGr, hFin, f, hinj.mono hsub, fun x hx y hy ↦ hpart x (hsub hx) y (hsub hy) ?_⟩
  exact Finset.mem_coe.mpr (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩))

/-- Every finite group is LEF. -/
theorem IsLEF.of_finite [Finite G] : IsLEF G :=
  fun _ ↦ ⟨G, inferInstance, inferInstance, id, Set.injOn_id _, fun _ _ _ _ ↦ rfl⟩

/-- Every residually finite group is locally embeddable into finite groups (`IsLEF`). -/
theorem ResiduallyFinite.isLEF [ResiduallyFinite G] : IsLEF G := by
  classical
  intro F
  have hsep : ∀ s : Finset (G × G), (∀ p ∈ s, p.1 ≠ p.2) → ∃ N : FiniteIndexNormalSubgroup G,
      ∀ p ∈ s, (p.1 : G ⧸ N.toSubgroup) ≠ (p.2 : G ⧸ N.toSubgroup) := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨.ofSubgroup ⊤, by simp⟩
    | @insert p s _ ih =>
      obtain ⟨N₁, hN₁⟩ := exists_finiteIndexNormalSubgroup_of_residuallyFinite p.1 p.2
        (hs p (Finset.mem_insert_self p s))
      obtain ⟨N₂, hN₂⟩ := ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
      refine ⟨N₁ ⊓ N₂, fun q hq heq ↦ ?_⟩
      rw [QuotientGroup.eq] at heq
      exact (Finset.mem_insert.mp hq).elim (fun hqp ↦ hN₁ (hqp ▸ QuotientGroup.eq.mpr heq.1))
        fun hqs ↦ hN₂ q hqs (QuotientGroup.eq.mpr heq.2)
  obtain ⟨N, hN⟩ := hsep ((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2) fun _ hp ↦ (Finset.mem_filter.mp hp).2
  exact ⟨G ⧸ N.toSubgroup, inferInstance, inferInstance, QuotientGroup.mk' N.toSubgroup,
    fun x hx y hy hxy ↦ by_contra fun hne ↦
      hN (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩) hxy,
    fun x _ y _ ↦ map_mul _ x y⟩

/-- The LEF property is preserved under injective group homomorphisms. -/
theorem IsLEF.of_injective (hH : IsLEF H) (φ : G →* H) (hφ : Function.Injective φ) : IsLEF G := by
  classical
  intro F
  obtain ⟨Q, hGr, hFin, f, hinj, hmul⟩ := hH (F.image φ)
  refine ⟨Q, hGr, hFin, f ∘ φ, fun x hx y hy hxy ↦ hφ (hinj
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hx))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hy)) hxy), fun x hx y hy ↦ ?_⟩
  simpa only [Function.comp_apply, map_mul] using
    hmul (φ x) (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hx))
      (φ y) (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hy))

/-- The LEF property is invariant under multiplicative group isomorphisms. -/
theorem _root_.MulEquiv.isLEF_iff (e : G ≃* H) : Group.IsLEF G ↔ Group.IsLEF H :=
  ⟨fun hG ↦ hG.of_injective e.symm.toMonoidHom e.symm.injective,
    fun hH ↦ hH.of_injective e.toMonoidHom e.injective⟩

/-- The LEF property is closed under binary direct products. -/
theorem IsLEF.prod (hG : IsLEF G) (hH : IsLEF H) : IsLEF (G × H) := by
  classical
  intro F
  obtain ⟨Q₁, _, _, f₁, hinj₁, hmul₁⟩ := hG (F.image Prod.fst)
  obtain ⟨Q₂, _, _, f₂, hinj₂, hmul₂⟩ := hH (F.image Prod.snd)
  refine ⟨Q₁ × Q₂, inferInstance, inferInstance, fun p ↦ (f₁ p.1, f₂ p.2),
    fun x hx y hy hxy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rcases Prod.ext_iff.mp hxy with ⟨h₁, h₂⟩
    exact Prod.ext (hinj₁ (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hx))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hy)) h₁)
      (hinj₂ (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hx))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hy)) h₂)
  · exact Prod.ext (hmul₁ x.1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hx))
      y.1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hy)))
      (hmul₂ x.2 (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hx))
        y.2 (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hy)))

/-- The LEF property is closed under arbitrary indexed direct products. -/
theorem IsLEF.pi {ι : Type u} {P : ι → Type u} [∀ j, Group (P j)] (hP : ∀ j, IsLEF (P j)) :
    IsLEF (∀ j, P j) := by
  classical
  intro F
  let pairs := (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2
  choose sep sep_spec using
    fun p : pairs ↦ Function.ne_iff.mp (Finset.mem_filter.mp p.property).2
  let J₀ : Finset ι := Finset.univ.image sep
  choose Q hGr hFin f hf using fun j : J₀ ↦ hP j.val (F.image fun x ↦ x j.val)
  refine ⟨∀ j : J₀, Q j, inferInstance, inferInstance, fun x j ↦ f j (x j.val),
    fun x hx y hy hxy ↦ by_contra fun hne ↦ ?_, fun x hx y hy ↦ funext fun j ↦ ?_⟩
  · let p : pairs := ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩⟩
    let j₀ : J₀ := ⟨sep p, Finset.mem_image_of_mem sep (Finset.mem_univ p)⟩
    exact sep_spec p ((hf j₀).1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) (congrFun hxy j₀))
  · exact (hf j).2 (x j.val) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      (y j.val) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))

/-- In any finite group `Q`, if `y * x = x * x * y` and `z * (x * x) = x * x * z`, then
`z * x = x * z`. -/
theorem commute_of_mul_eq_sq_mul_of_finite {Q : Type*} [Group Q] [Finite Q] {x y z : Q}
    (hy : y * x = x * x * y) (hz : z * (x * x) = x * x * z) : z * x = x * z := by
  have : Fintype Q := Fintype.ofFinite Q
  have hpow : ∀ n : ℕ, y * x ^ n = (x * x) ^ n * y := fun n ↦ Nat.rec (by simp)
    (fun k ih ↦ by rw [pow_succ, ← mul_assoc, ih, mul_assoc, hy, ← mul_assoc, ← pow_succ]) n
  have hiter : ∀ k : ℕ, y ^ k * x = x ^ (2 ^ k) * y ^ k := fun k ↦ Nat.rec (by simp)
    (fun k ih ↦ by rw [pow_succ', mul_assoc, ih, ← mul_assoc, hpow (2 ^ k), mul_assoc, ← sq,
      ← pow_mul, ← pow_succ']) k
  have hcard := hiter (Fintype.card Q)
  rw [pow_card_eq_one, one_mul, mul_one] at hcard
  have hexp : 2 ^ Fintype.card Q = 2 * 2 ^ (Fintype.card Q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel Fintype.card_pos, pow_succ']
  rw [hexp, pow_mul, sq] at hcard
  exact hcard ▸ (((commute_iff_eq z (x * x)).mpr hz).pow_right (2 ^ (Fintype.card Q - 1))).eq

/-- Any group with `b * a = a * a * b`, `c * (a * a) = a * a * c`, and `c * a ≠ a * c` fails LEF. -/
theorem not_isLEF_of_mul_eq_sq_mul {a b c : G}
    (hb : b * a = a * a * b) (hc : c * (a * a) = a * a * c) (hne : c * a ≠ a * c) : ¬ IsLEF G := by
  classical
  intro hLEF
  let F : Finset G := {a, b, c, a * a, c * a, a * c}
  obtain ⟨Q, _, _, φ, hinj, hmul⟩ := hLEF F
  have hφa2 : φ (a * a) = φ a * φ a := hmul a (by simp [F]) a (by simp [F])
  have hφb : φ b * φ a = φ a * φ a * φ b := by
    rw [← hmul b (by simp [F]) a (by simp [F]), hb, hmul (a * a) (by simp [F]) b (by simp [F]),
      hφa2]
  have hφc : φ c * (φ a * φ a) = φ a * φ a * φ c := by
    rw [← hφa2, ← hmul c (by simp [F]) (a * a) (by simp [F]), hc,
      hmul (a * a) (by simp [F]) c (by simp [F])]
  have hcomm : φ c * φ a = φ a * φ c := commute_of_mul_eq_sq_mul_of_finite hφb hφc
  rw [← hmul c (by simp [F]) a (by simp [F]), ← hmul a (by simp [F]) c (by simp [F])] at hcomm
  exact hne (hinj (by simp [F]) (by simp [F]) hcomm)

end LEF

/-- Unit vertical shift `(k, n) ↦ (k, n + 1)` on `ℤ × ℤ`. -/
def permIntProdA : Equiv.Perm (ℤ × ℤ) :=
  ⟨fun p ↦ (p.1, p.2 + 1), fun p ↦ (p.1, p.2 - 1), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩

/-- Evaluating `Group.permIntProdA` at `p` shifts the second coordinate by `+1`. -/
@[simp, grind =] theorem permIntProdA_apply (p : ℤ × ℤ) : permIntProdA p = (p.1, p.2 + 1) := (rfl)

/-- Evaluating `Group.permIntProdA.symm` at `p` shifts the second coordinate by `-1`. -/
@[simp, grind =] theorem permIntProdA_symm_apply (p : ℤ × ℤ) :
    permIntProdA.symm p = (p.1, p.2 - 1) := (rfl)

/-- Dyadic-folding bijection `(k, n) ↦ (k / 2, 2 * n + k % 2)` on `ℤ × ℤ`. -/
def permIntProdB : Equiv.Perm (ℤ × ℤ) :=
  ⟨fun p ↦ (p.1 / 2, 2 * p.2 + p.1 % 2), fun p ↦ (2 * p.1 + p.2 % 2, p.2 / 2),
    fun ⟨_, _⟩ ↦ by ext <;> (dsimp; omega), fun ⟨_, _⟩ ↦ by ext <;> (dsimp; omega)⟩

/-- Evaluating `Group.permIntProdB` at `p` gives `(p.1 / 2, 2 * p.2 + p.1 % 2)`. -/
@[simp, grind =] theorem permIntProdB_apply (p : ℤ × ℤ) :
    permIntProdB p = (p.1 / 2, 2 * p.2 + p.1 % 2) := (rfl)

/-- Evaluating `Group.permIntProdB.symm` at `p` gives `(2 * p.1 + p.2 % 2, p.2 / 2)`. -/
@[simp, grind =] theorem permIntProdB_symm_apply (p : ℤ × ℤ) :
    permIntProdB.symm p = (2 * p.1 + p.2 % 2, p.2 / 2) := (rfl)

/-- Parity-shearing bijection `(k, n) ↦ (k + n % 2, n)` on `ℤ × ℤ`. -/
def permIntProdC : Equiv.Perm (ℤ × ℤ) :=
  ⟨fun p ↦ (p.1 + p.2 % 2, p.2), fun p ↦ (p.1 - p.2 % 2, p.2),
    fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩

/-- Evaluating `Group.permIntProdC` at `p` gives `(p.1 + p.2 % 2, p.2)`. -/
@[simp, grind =] theorem permIntProdC_apply (p : ℤ × ℤ) :
    permIntProdC p = (p.1 + p.2 % 2, p.2) := (rfl)

/-- Evaluating `Group.permIntProdC.symm` at `p` gives `(p.1 - p.2 % 2, p.2)`. -/
@[simp, grind =] theorem permIntProdC_symm_apply (p : ℤ × ℤ) :
    permIntProdC.symm p = (p.1 - p.2 % 2, p.2) := (rfl)

/-- Relation `permIntProdB * permIntProdA = permIntProdA * permIntProdA * permIntProdB`. -/
theorem permIntProdB_mul_permIntProdA :
    permIntProdB * permIntProdA = permIntProdA * permIntProdA * permIntProdB := by
  ext ⟨k, n⟩
  · rfl
  · simp; omega

/-- Relation `permIntProdC * (permIntProdA * permIntProdA) = permIntProdA ^ 2 * permIntProdC`. -/
theorem permIntProdC_mul_permIntProdA_sq :
    permIntProdC * (permIntProdA * permIntProdA) =
      permIntProdA * permIntProdA * permIntProdC := by
  ext ⟨k, n⟩
  · simp; omega
  · rfl

/-- Non-commutation `permIntProdC * permIntProdA ≠ permIntProdA * permIntProdC`. -/
theorem permIntProdC_mul_permIntProdA_ne :
    permIntProdC * permIntProdA ≠ permIntProdA * permIntProdC := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (ℤ × ℤ) ↦ (σ ((0 : ℤ), (0 : ℤ))).1) h
  revert h0; decide

/-- The permutation group `Equiv.Perm (ℤ × ℤ)` is not locally embeddable into finite groups. -/
theorem not_isLEF_perm_int_prod : ¬ IsLEF (Equiv.Perm (ℤ × ℤ)) :=
  not_isLEF_of_mul_eq_sq_mul permIntProdB_mul_permIntProdA permIntProdC_mul_permIntProdA_sq
    permIntProdC_mul_permIntProdA_ne

/-- The permutation group `Equiv.Perm (ℤ × ℤ)` is not residually finite. -/
theorem not_residuallyFinite_perm_int_prod : ¬ ResiduallyFinite (Equiv.Perm (ℤ × ℤ)) :=
  fun hRF ↦ not_isLEF_perm_int_prod (@ResiduallyFinite.isLEF _ _ hRF)

/-- Nontrivial group witness satisfying `Group.IsLEF`. -/
theorem exists_isLEF_nontrivial :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), IsLEF G :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, IsLEF.of_finite⟩

/-- Nontrivial group witness refuting `Group.IsLEF`. -/
theorem exists_not_isLEF_nontrivial :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), ¬ IsLEF G :=
  ⟨Equiv.Perm (ℤ × ℤ), inferInstance,
    ⟨⟨permIntProdC * permIntProdA, permIntProdA * permIntProdC, permIntProdC_mul_permIntProdA_ne⟩⟩,
    not_isLEF_perm_int_prod⟩

end Group
