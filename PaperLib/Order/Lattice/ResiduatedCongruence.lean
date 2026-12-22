module

public import PaperLib.Order.Lattice.ResiduatedLattice
public import PaperLib.Order.Lattice.ZeroOneCongruence

/-!
# Multiplicative $1$-Filters, Congruences, and Quotient Residuated Lattices

This module develops the congruence and quotient theory of residuated lattices under standard Lean
axioms: multiplicative $1$-filters, normal filters, set-modelled lattice congruences factored onto
Mathlib's `LatticeCon` (with order isomorphism `ResiduatedLattice.latticeConOrderIso`), two-sided
residuated lattice congruences, their complete lattice structures under inclusion, the canonical
order isomorphism $\Theta : \mathrm{NFi}\,\mathbf{A} \simeq_o \mathrm{Con}\,\mathbf{A}$ between
normal multiplicative $1$-filters and residuated lattice congruences, and quotient residuated
lattices $A / \theta$ together with their canonical operation-preserving projection. It also
re-exports `PaperLib.Order.Lattice.ResiduatedLattice` and
`PaperLib.Order.Lattice.ZeroOneCongruence`.

## Main declarations

- `ResiduatedLattice.IsLatticeCongruence`, `ResiduatedLattice.IsLatticeCongruence.toLatticeCon`,
  `ResiduatedLattice.latticeConOrderIso`: set-of-pairs lattice congruences factored onto Mathlib's
  `LatticeCon` and the canonical order isomorphism
  `LatticeCon L ≃o {θ : Set (L × L) // IsLatticeCongruence θ}`.
- `ResiduatedLattice.IsMultiplicativeOneFilter`, `ResiduatedLattice.IsNormalRLFilter`,
  `ResiduatedLattice.RLFilter`, `ResiduatedLattice.NormalRLFilter`: multiplicative $1$-filters and
  normal filters of a residuated lattice, equipped with complete lattice structures under inclusion.
- `ResiduatedLattice.IsRLCongruence`, `ResiduatedLattice.RLCon`: two-sided residuated lattice
  congruences, equipped with a complete lattice structure under inclusion and forgetful map to
  `LatticeCon`.
- `ResiduatedLattice.lThetaRel`, `ResiduatedLattice.rThetaRel`,
  `ResiduatedLattice.isNormalRLFilter_iff_lThetaRel_eq_rThetaRel`, `ResiduatedLattice.cTheta`,
  `ResiduatedLattice.upOneOfRLCon`, `ResiduatedLattice.cThetaOrderIso`: left and right filter
  congruence relations, characterization of normality, and the normal filter–congruence order
  isomorphism $\mathrm{NFi}\,\mathbf{A} \simeq_o \mathrm{Con}\,\mathbf{A}$.
- `ResiduatedLattice.QuotientRL`, `ResiduatedLattice.QuotientRL.mk`,
  `ResiduatedLattice.QuotientRL.instResiduatedLattice`,
  `ResiduatedLattice.QuotientRL.mkPointedLatticeHom`: quotient residuated lattice modulo a
  two-sided congruence and operation-preserving quotient projection.

## References

- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, vol. 151, Elsevier,
  2007 (DOI: `10.1016/s0049-237x(07)x8002-9`).
- K. K. Blount and C. Tsinakis, "The Structure of Residuated Lattices", *International Journal of
  Algebra and Computation* (2003), DOI: `10.1142/s0218196703001511`.
- M. Ward and R. P. Dilworth, "Residuated Lattices", 1938, DOI: `10.1007/978-1-4899-3558-8_32`.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, 2011 (DOI: `10.1007/978-3-0348-0018-1`).
-/

public section

section LatticeCongruences

namespace ResiduatedLattice

/-- A subset $\theta \subseteq L \times L$ on a lattice `L` is a lattice congruence if it is the
relation of a Mathlib `LatticeCon L` (equivalently: an equivalence relation compatible with binary
joins `⊔` and binary meets `⊓`). -/
@[expose]
def IsLatticeCongruence {L : Type*} [Lattice L] (θ : Set (L × L)) : Prop :=
  ∃ c : LatticeCon L, {p : L × L | c p.1 p.2} = θ

variable {L : Type*} [Lattice L]

/-- Axiomatic characterization of `ResiduatedLattice.IsLatticeCongruence`. -/
@[simp, grind =]
lemma isLatticeCongruence_iff {θ : Set (L × L)} :
    IsLatticeCongruence θ ↔
      (∀ x : L, (x, x) ∈ θ) ∧ (∀ ⦃x y : L⦄, (x, y) ∈ θ → (y, x) ∈ θ) ∧
        (∀ ⦃x y z : L⦄, (x, y) ∈ θ → (y, z) ∈ θ → (x, z) ∈ θ) ∧
        (∀ ⦃a b c d : L⦄, (a, b) ∈ θ → (c, d) ∈ θ → (a ⊔ c, b ⊔ d) ∈ θ) ∧
        (∀ ⦃a b c d : L⦄, (a, b) ∈ θ → (c, d) ∈ θ → (a ⊓ c, b ⊓ d) ∈ θ) :=
  ⟨fun ⟨c, hc⟩ ↦ hc ▸ ⟨c.refl, fun _ _ h ↦ c.symm h, fun _ _ _ h₁ h₂ ↦ c.trans h₁ h₂,
    fun _ _ _ _ h₁ h₂ ↦ c.sup h₁ h₂, fun _ _ _ _ h₁ h₂ ↦ c.inf h₁ h₂⟩,
   fun ⟨hrefl, hsymm, htrans, hsup, hinf⟩ ↦
     ⟨{ r := fun x y ↦ (x, y) ∈ θ, iseqv := ⟨hrefl, fun h ↦ hsymm h, fun h₁ h₂ ↦ htrans h₁ h₂⟩,
        inf := fun h₁ h₂ ↦ hinf h₁ h₂, sup := fun h₁ h₂ ↦ hsup h₁ h₂ }, rfl⟩⟩

namespace IsLatticeCongruence

variable {θ : Set (L × L)}

/-- Reflexivity of a lattice congruence. -/
lemma refl (hθ : IsLatticeCongruence θ) (x : L) : (x, x) ∈ θ :=
  let ⟨c, hc⟩ := hθ; hc ▸ c.refl x

/-- Symmetry of a lattice congruence. -/
lemma symm (hθ : IsLatticeCongruence θ) {x y : L} (h : (x, y) ∈ θ) : (y, x) ∈ θ := by
  rcases hθ with ⟨c, rfl⟩; exact c.symm h

/-- Transitivity of a lattice congruence. -/
lemma trans (hθ : IsLatticeCongruence θ) {x y z : L} (h₁ : (x, y) ∈ θ) (h₂ : (y, z) ∈ θ) :
    (x, z) ∈ θ := by
  rcases hθ with ⟨c, rfl⟩; exact c.trans h₁ h₂

/-- Compatibility of a lattice congruence with binary joins. -/
lemma sup_compat (hθ : IsLatticeCongruence θ) {a b c d : L} (h₁ : (a, b) ∈ θ) (h₂ : (c, d) ∈ θ) :
    (a ⊔ c, b ⊔ d) ∈ θ := by
  rcases hθ with ⟨c', rfl⟩; exact c'.sup h₁ h₂

/-- Compatibility of a lattice congruence with binary meets. -/
lemma inf_compat (hθ : IsLatticeCongruence θ) {a b c d : L} (h₁ : (a, b) ∈ θ) (h₂ : (c, d) ∈ θ) :
    (a ⊓ c, b ⊓ d) ∈ θ := by
  rcases hθ with ⟨c', rfl⟩; exact c'.inf h₁ h₂

/-- The `Setoid` induced by a lattice congruence `θ : Set (L × L)`. -/
@[instance_reducible, expose]
def toSetoid (hθ : IsLatticeCongruence θ) : Setoid L where
  r x y := (x, y) ∈ θ
  iseqv := ⟨hθ.refl, fun h ↦ hθ.symm h, fun h₁ h₂ ↦ hθ.trans h₁ h₂⟩

/-- Definitional expansion of the relation of `IsLatticeCongruence.toSetoid`. -/
lemma toSetoid_def (hθ : IsLatticeCongruence θ) : hθ.toSetoid.r = fun x y ↦ (x, y) ∈ θ := rfl

/-- Equivalence characterization of `IsLatticeCongruence.toSetoid`. -/
@[simp]
lemma toSetoid_rel (hθ : IsLatticeCongruence θ) (x y : L) : hθ.toSetoid x y ↔ (x, y) ∈ θ := Iff.rfl

/-- Bundle a set-of-pairs lattice congruence `hθ : IsLatticeCongruence θ` as a Mathlib
`LatticeCon L`. -/
@[expose]
def toLatticeCon (hθ : IsLatticeCongruence θ) : LatticeCon L where
  toSetoid := hθ.toSetoid
  inf h₁ h₂ := hθ.inf_compat h₁ h₂
  sup h₁ h₂ := hθ.sup_compat h₁ h₂

/-- Definitional expansion of the relation of `IsLatticeCongruence.toLatticeCon`. -/
lemma toLatticeCon_def (hθ : IsLatticeCongruence θ) :
    (hθ.toLatticeCon : L → L → Prop) = fun x y ↦ (x, y) ∈ θ := rfl

/-- Pointwise evaluation of `IsLatticeCongruence.toLatticeCon`. -/
@[simp, grind =]
lemma toLatticeCon_apply (hθ : IsLatticeCongruence θ) (x y : L) :
    hθ.toLatticeCon x y ↔ (x, y) ∈ θ := Iff.rfl

end IsLatticeCongruence

/-- Every Mathlib `LatticeCon L` induces a set of pairs satisfying `IsLatticeCongruence`. -/
lemma _root_.LatticeCon.isLatticeCongruence (c : LatticeCon L) :
    IsLatticeCongruence {p : L × L | c p.1 p.2} :=
  ⟨c, rfl⟩

/-- Canonical order isomorphism connecting Mathlib's `LatticeCon L` directly to the subtype
`{θ : Set (L × L) // IsLatticeCongruence θ}` ordered by set inclusion. -/
@[expose]
def latticeConOrderIso : LatticeCon L ≃o {θ : Set (L × L) // IsLatticeCongruence θ} where
  toFun c := ⟨{p : L × L | c p.1 p.2}, c.isLatticeCongruence⟩
  invFun θ := θ.property.toLatticeCon
  left_inv _ := LatticeCon.ext fun _ _ ↦ Iff.rfl
  right_inv _ := Subtype.ext (Set.ext fun ⟨_, _⟩ ↦ Iff.rfl)
  map_rel_iff' := ⟨fun h x y hxy ↦ @h (x, y) hxy, fun h ⟨_, _⟩ hxy ↦ h hxy⟩

/-- Definitional expansion of the forward map of `ResiduatedLattice.latticeConOrderIso`. -/
lemma latticeConOrderIso_def :
    (latticeConOrderIso : LatticeCon L → {θ : Set (L × L) // IsLatticeCongruence θ}) =
      fun c ↦ ⟨{p : L × L | c p.1 p.2}, c.isLatticeCongruence⟩ := rfl

/-- Underlying set of pairs of `ResiduatedLattice.latticeConOrderIso c`. -/
@[simp, grind =]
lemma latticeConOrderIso_apply_val (c : LatticeCon L) :
    (latticeConOrderIso c).val = {p : L × L | c p.1 p.2} := rfl

/-- Pointwise evaluation of the inverse of `ResiduatedLattice.latticeConOrderIso`. -/
@[simp, grind =]
lemma latticeConOrderIso_symm_apply (θ : {θ : Set (L × L) // IsLatticeCongruence θ}) :
    latticeConOrderIso.symm θ = θ.property.toLatticeCon := rfl

/-- The quotient order relation $x \le_\theta y$ induced by `θ : Set (L × L)`, defined by
`(x ⊔ y, y) ∈ θ`. -/
@[expose]
def leModCon (θ : Set (L × L)) (x y : L) : Prop := (x ⊔ y, y) ∈ θ

/-- Definitional expansion of `ResiduatedLattice.leModCon`. -/
lemma leModCon_def (θ : Set (L × L)) (x y : L) : leModCon θ x y = ((x ⊔ y, y) ∈ θ) := rfl

/-- Equivalence characterization of `ResiduatedLattice.leModCon`. -/
@[simp, grind =]
lemma leModCon_iff {θ : Set (L × L)} {x y : L} : leModCon θ x y ↔ (x ⊔ y, y) ∈ θ := Iff.rfl

/-- Meet characterization of the quotient preorder: $x \le_\theta y \iff (x, x \sqcap y) \in \theta$
for any lattice congruence $\theta$. -/
lemma IsLatticeCongruence.leModCon_iff_inf {θ : Set (L × L)} (hθ : IsLatticeCongruence θ)
    {x y : L} : leModCon θ x y ↔ (x, x ⊓ y) ∈ θ :=
  ⟨fun h ↦ by simpa [inf_sup_self] using hθ.inf_compat (hθ.refl x) h,
   fun h ↦ by
     simpa [leModCon_iff, sup_comm (x ⊓ y) y, inf_comm x y, sup_inf_self] using
       hθ.sup_compat h (hθ.refl y)⟩

/-- Antisymmetry characterization of a lattice congruence:
$(x, y) \in \theta \iff x \le_\theta y \wedge y \le_\theta x$. -/
lemma IsLatticeCongruence.mem_iff_leModCon_and_leModCon {θ : Set (L × L)}
    (hθ : IsLatticeCongruence θ) {x y : L} :
    (x, y) ∈ θ ↔ leModCon θ x y ∧ leModCon θ y x := by
  refine ⟨fun h ↦ ⟨by simpa [leModCon_iff] using hθ.sup_compat h (hθ.refl y),
    by simpa [leModCon_iff] using hθ.sup_compat (hθ.symm h) (hθ.refl x)⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [leModCon_iff, sup_comm] at h₂
  exact hθ.trans (hθ.symm h₂) h₁

/-- The lattice order implies the quotient preorder $x \le_\theta y$ for any lattice congruence
$\theta$. -/
lemma IsLatticeCongruence.leModCon_of_le {θ : Set (L × L)} (hθ : IsLatticeCongruence θ)
    {x y : L} (hxy : x ≤ y) : leModCon θ x y := by
  simpa [leModCon_iff, sup_eq_right.mpr hxy] using hθ.refl y

/-- Transitivity of the quotient preorder $x \le_\theta y$ for any lattice congruence $\theta$. -/
lemma IsLatticeCongruence.leModCon_trans {θ : Set (L × L)} (hθ : IsLatticeCongruence θ)
    {x y z : L} (hxy : leModCon θ x y) (hyz : leModCon θ y z) : leModCon θ x z := by
  have h2 : (x ⊔ y ⊔ z, z) ∈ θ := hθ.trans (hθ.sup_compat hxy (hθ.refl z)) hyz
  have h3 : (x ⊔ (x ⊔ y ⊔ z), x ⊔ z) ∈ θ := hθ.sup_compat (hθ.refl x) h2
  have h_eq : x ⊔ (x ⊔ y ⊔ z) = x ⊔ y ⊔ z := by rw [← sup_assoc, ← sup_assoc, sup_idem]
  rw [h_eq] at h3
  exact hθ.trans (hθ.symm h3) h2

private lemma inf_inf_self_left (x y z : L) : (x ⊓ y) ⊓ (x ⊓ z) = x ⊓ (y ⊓ z) := by
  rw [inf_assoc, ← inf_assoc y x z, inf_comm y x, inf_assoc, ← inf_assoc, inf_idem]

end ResiduatedLattice

end LatticeCongruences

section FiltersAndCongruences

namespace ResiduatedLattice

variable {A : Type*} [ResiduatedLattice A]

/-- A multiplicative $1$-filter on a residuated lattice `A` is a subset `F : Set A` containing `1`,
upward-closed with respect to `≤`, closed under binary meets `⊓`, and closed under monoidal
multiplication `*`. -/
@[expose]
def IsMultiplicativeOneFilter (F : Set A) : Prop :=
  (1 : A) ∈ F ∧ (∀ ⦃x y : A⦄, x ∈ F → x ≤ y → y ∈ F) ∧
    (∀ ⦃x y : A⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F) ∧ (∀ ⦃x y : A⦄, x ∈ F → y ∈ F → x * y ∈ F)

/-- Definitional unfolding of `ResiduatedLattice.IsMultiplicativeOneFilter`. -/
@[simp, grind =]
lemma isMultiplicativeOneFilter_iff {F : Set A} :
    IsMultiplicativeOneFilter F ↔
      (1 : A) ∈ F ∧ (∀ ⦃x y : A⦄, x ∈ F → x ≤ y → y ∈ F) ∧
        (∀ ⦃x y : A⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F) ∧ (∀ ⦃x y : A⦄, x ∈ F → y ∈ F → x * y ∈ F) :=
  Iff.rfl

/-- A multiplicative $1$-filter `F` on a residuated lattice `A` is normal if for all `x, y : A`,
`ldiv x y ∈ F ↔ rdiv y x ∈ F`. -/
@[expose]
def IsNormalRLFilter (F : Set A) : Prop :=
  IsMultiplicativeOneFilter F ∧ ∀ x y : A, ldiv x y ∈ F ↔ rdiv y x ∈ F

/-- Definitional unfolding of `ResiduatedLattice.IsNormalRLFilter`. -/
@[simp, grind =]
lemma isNormalRLFilter_iff {F : Set A} :
    IsNormalRLFilter F ↔
      IsMultiplicativeOneFilter F ∧ ∀ x y : A, ldiv x y ∈ F ↔ rdiv y x ∈ F :=
  Iff.rfl

/-- In a commutative residuated lattice, every multiplicative $1$-filter is normal. -/
lemma IsComm.isNormalRLFilter_of_isMultiplicativeOneFilter (hcomm : IsComm A) {F : Set A}
    (hF : IsMultiplicativeOneFilter F) : IsNormalRLFilter F :=
  ⟨hF, fun x y ↦ by rw [hcomm.ldiv_eq_rdiv]⟩

variable (A) in
/-- The type $\mathrm{Fi}\,\mathbf{A}$ of all multiplicative $1$-filters of a residuated lattice
`A`, ordered by set inclusion. -/
@[expose]
def RLFilter : Type _ := {F : Set A // IsMultiplicativeOneFilter F}

variable (A) in
/-- The type $\mathrm{NFi}\,\mathbf{A}$ of all normal multiplicative $1$-filters of a residuated
lattice `A`, ordered by set inclusion. -/
@[expose]
def NormalRLFilter : Type _ := {F : Set A // IsNormalRLFilter F}

namespace RLFilter

variable (A) in
/-- Definitional expansion of `ResiduatedLattice.RLFilter`. -/
lemma rlFilter_def : RLFilter A = {F : Set A // IsMultiplicativeOneFilter F} := rfl

/-- `SetLike` structure on `RLFilter A` identifying a filter with its underlying carrier set. -/
instance instSetLike : SetLike (RLFilter A) A := ⟨Subtype.val, Subtype.val_injective⟩

/-- Two multiplicative $1$-filters are equal iff they have the same elements. -/
@[ext]
lemma ext {F G : RLFilter A} (h : ∀ x : A, x ∈ F ↔ x ∈ G) : F = G := SetLike.ext h

/-- The monoidal unit `1` belongs to every multiplicative $1$-filter. -/
lemma one_mem (F : RLFilter A) : (1 : A) ∈ F := F.property.1

/-- Every multiplicative $1$-filter is upward-closed. -/
lemma mem_of_le (F : RLFilter A) {x y : A} (hx : x ∈ F) (hxy : x ≤ y) : y ∈ F :=
    F.property.2.1 hx hxy

/-- Every multiplicative $1$-filter is closed under binary meets. -/
lemma inf_mem (F : RLFilter A) {x y : A} (hx : x ∈ F) (hy : y ∈ F) : x ⊓ y ∈ F :=
    F.property.2.2.1 hx hy

/-- Every multiplicative $1$-filter is closed under multiplication. -/
lemma mul_mem (F : RLFilter A) {x y : A} (hx : x ∈ F) (hy : y ∈ F) : x * y ∈ F :=
    F.property.2.2.2 hx hy

/-- Any intersection of a family of multiplicative $1$-filters is a multiplicative $1$-filter. -/
lemma isMultiplicativeOneFilter_sInf_pred (P : RLFilter A → Prop) :
    IsMultiplicativeOneFilter {x : A | ∀ F : RLFilter A, P F → x ∈ F} :=
  ⟨fun F _ ↦ F.one_mem, fun _ _ hx hxy F hF ↦ F.mem_of_le (hx F hF) hxy,
   fun _ _ hx hy F hF ↦ F.inf_mem (hx F hF) (hy F hF),
   fun _ _ hx hy F hF ↦ F.mul_mem (hx F hF) (hy F hF)⟩

/-- Complete lattice structure on `RLFilter A` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (RLFilter A) where
  le F G := (F : Set A) ⊆ (G : Set A)
  lt F G := (F : Set A) ⊆ (G : Set A) ∧ ¬ (G : Set A) ⊆ (F : Set A)
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h := h₂ (h₁ h)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Set.Subset.antisymm h₁ h₂)
  inf F G := ⟨(F : Set A) ∩ (G : Set A),
    ⟨⟨F.one_mem, G.one_mem⟩, fun _ _ hx hxy ↦ ⟨F.mem_of_le hx.1 hxy, G.mem_of_le hx.2 hxy⟩,
     fun _ _ hx hy ↦ ⟨F.inf_mem hx.1 hy.1, G.inf_mem hx.2 hy.2⟩,
     fun _ _ hx hy ↦ ⟨F.mul_mem hx.1 hy.1, G.mul_mem hx.2 hy.2⟩⟩⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sup F G := ⟨{x : A | ∀ H : RLFilter A, (F : Set A) ⊆ H → (G : Set A) ⊆ H → x ∈ H},
    ⟨fun H _ _ ↦ H.one_mem, fun _ _ hx hxy H hFH hGH ↦ H.mem_of_le (hx H hFH hGH) hxy,
     fun _ _ hx hy H hFH hGH ↦ H.inf_mem (hx H hFH hGH) (hy H hFH hGH),
     fun _ _ hx hy H hFH hGH ↦ H.mul_mem (hx H hFH hGH) (hy H hFH hGH)⟩⟩
  le_sup_left _ _ _ hx _ hFH _ := hFH hx
  le_sup_right _ _ _ hx _ _ hGH := hGH hx
  sup_le _ _ K hFK hGK _ hx := hx K hFK hGK
  sInf 𝒮 := ⟨{x : A | ∀ F ∈ 𝒮, x ∈ F}, isMultiplicativeOneFilter_sInf_pred (· ∈ 𝒮)⟩
  isGLB_sInf _ := ⟨fun _ hF _ hx ↦ hx _ hF, fun _ hK _ hx _ hF ↦ hK hF hx⟩
  sSup 𝒮 := ⟨{x : A | ∀ H : RLFilter A, (∀ F ∈ 𝒮, (F : Set A) ⊆ H) → x ∈ H},
    ⟨fun H _ ↦ H.one_mem, fun _ _ hx hxy H hH ↦ H.mem_of_le (hx H hH) hxy,
     fun _ _ hx hy H hH ↦ H.inf_mem (hx H hH) (hy H hH),
     fun _ _ hx hy H hH ↦ H.mul_mem (hx H hH) (hy H hH)⟩⟩
  isLUB_sSup _ := ⟨fun _ hF _ hx _ hH ↦ hH _ hF hx, fun K hK _ hx ↦ hx K hK⟩
  top := ⟨Set.univ, ⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩⟩
  le_top _ _ _ := trivial
  bot := ⟨{x : A | ∀ F : RLFilter A, x ∈ F},
    ⟨fun F ↦ F.one_mem, fun _ _ hx hxy F ↦ F.mem_of_le (hx F) hxy,
     fun _ _ hx hy F ↦ F.inf_mem (hx F) (hy F), fun _ _ hx hy F ↦ F.mul_mem (hx F) (hy F)⟩⟩
  bot_le F _ hx := hx F

/-- Membership criterion for an infimum of multiplicative $1$-filters. -/
@[simp, grind =]
lemma mem_sInf_iff {𝒮 : Set (RLFilter A)} {x : A} : x ∈ sInf 𝒮 ↔ ∀ F ∈ 𝒮, x ∈ F := Iff.rfl

end RLFilter

namespace NormalRLFilter

variable (A) in
/-- Definitional expansion of `ResiduatedLattice.NormalRLFilter`. -/
lemma normalRLFilter_def : NormalRLFilter A = {F : Set A // IsNormalRLFilter F} := rfl

/-- `SetLike` structure on `NormalRLFilter A` identifying a normal filter with its carrier set. -/
instance instSetLike : SetLike (NormalRLFilter A) A := ⟨Subtype.val, Subtype.val_injective⟩

/-- Two normal multiplicative $1$-filters are equal iff they have the same elements. -/
@[ext]
lemma ext {F G : NormalRLFilter A} (h : ∀ x : A, x ∈ F ↔ x ∈ G) : F = G := SetLike.ext h

/-- The underlying `RLFilter` of a normal filter `F`. -/
@[expose]
def toRLFilter (F : NormalRLFilter A) : RLFilter A := ⟨F.val, F.property.1⟩

/-- The underlying carrier set of `F.toRLFilter` coincides with that of `F`. -/
lemma toRLFilter_def (F : NormalRLFilter A) : (F.toRLFilter : Set A) = (F : Set A) := rfl

/-- Membership in `F.toRLFilter` coincides with membership in `F`. -/
@[simp, grind =]
lemma mem_toRLFilter {F : NormalRLFilter A} {x : A} : x ∈ F.toRLFilter ↔ x ∈ F := Iff.rfl

/-- Normality condition for a bundled `NormalRLFilter`: $x \backslash y \in F \iff y / x \in F$. -/
lemma isNormal (F : NormalRLFilter A) (x y : A) : ldiv x y ∈ F ↔ rdiv y x ∈ F := F.property.2 x y

/-- Complete lattice structure on `NormalRLFilter A` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (NormalRLFilter A) where
  le F G := (F : Set A) ⊆ (G : Set A)
  lt F G := (F : Set A) ⊆ (G : Set A) ∧ ¬ (G : Set A) ⊆ (F : Set A)
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h := h₂ (h₁ h)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Set.Subset.antisymm h₁ h₂)
  inf F G := ⟨(F : Set A) ∩ (G : Set A),
    ⟨⟨⟨F.toRLFilter.one_mem, G.toRLFilter.one_mem⟩,
      fun _ _ hx hxy ↦ ⟨F.toRLFilter.mem_of_le hx.1 hxy, G.toRLFilter.mem_of_le hx.2 hxy⟩,
      fun _ _ hx hy ↦ ⟨F.toRLFilter.inf_mem hx.1 hy.1, G.toRLFilter.inf_mem hx.2 hy.2⟩,
      fun _ _ hx hy ↦ ⟨F.toRLFilter.mul_mem hx.1 hy.1, G.toRLFilter.mul_mem hx.2 hy.2⟩⟩,
     fun x y ↦ and_congr (F.isNormal x y) (G.isNormal x y)⟩⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sup F G := ⟨{x : A | ∀ H : NormalRLFilter A, (F : Set A) ⊆ H → (G : Set A) ⊆ H → x ∈ H},
    ⟨⟨fun H _ _ ↦ H.toRLFilter.one_mem,
      fun _ _ hx hxy H hFH hGH ↦ H.toRLFilter.mem_of_le (hx H hFH hGH) hxy,
      fun _ _ hx hy H hFH hGH ↦ H.toRLFilter.inf_mem (hx H hFH hGH) (hy H hFH hGH),
      fun _ _ hx hy H hFH hGH ↦ H.toRLFilter.mul_mem (hx H hFH hGH) (hy H hFH hGH)⟩,
     fun x y ↦ forall_congr' fun H ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
       H.isNormal x y⟩⟩
  le_sup_left _ _ _ hx _ hFH _ := hFH hx
  le_sup_right _ _ _ hx _ _ hGH := hGH hx
  sup_le _ _ K hFK hGK _ hx := hx K hFK hGK
  sInf 𝒮 := ⟨{x : A | ∀ F ∈ 𝒮, x ∈ F},
    ⟨⟨fun F _ ↦ F.toRLFilter.one_mem,
      fun _ _ hx hxy F hF ↦ F.toRLFilter.mem_of_le (hx F hF) hxy,
      fun _ _ hx hy F hF ↦ F.toRLFilter.inf_mem (hx F hF) (hy F hF),
      fun _ _ hx hy F hF ↦ F.toRLFilter.mul_mem (hx F hF) (hy F hF)⟩,
     fun x y ↦ forall₂_congr fun F _ ↦ F.isNormal x y⟩⟩
  isGLB_sInf _ := ⟨fun _ hF _ hx ↦ hx _ hF, fun _ hK _ hx _ hF ↦ hK hF hx⟩
  sSup 𝒮 := ⟨{x : A | ∀ H : NormalRLFilter A, (∀ F ∈ 𝒮, (F : Set A) ⊆ H) → x ∈ H},
    ⟨⟨fun H _ ↦ H.toRLFilter.one_mem,
      fun _ _ hx hxy H hH ↦ H.toRLFilter.mem_of_le (hx H hH) hxy,
      fun _ _ hx hy H hH ↦ H.toRLFilter.inf_mem (hx H hH) (hy H hH),
      fun _ _ hx hy H hH ↦ H.toRLFilter.mul_mem (hx H hH) (hy H hH)⟩,
     fun x y ↦ forall_congr' fun H ↦ imp_congr_right fun _ ↦ H.isNormal x y⟩⟩
  isLUB_sSup _ := ⟨fun _ hF _ hx _ hH ↦ hH _ hF hx, fun K hK _ hx ↦ hx K hK⟩
  top := ⟨Set.univ, ⟨⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
    fun _ _ _ _ ↦ trivial⟩, fun _ _ ↦ Iff.rfl⟩⟩
  le_top _ _ _ := trivial
  bot := ⟨{x : A | ∀ F : NormalRLFilter A, x ∈ F},
    ⟨⟨fun F ↦ F.toRLFilter.one_mem, fun _ _ hx hxy F ↦ F.toRLFilter.mem_of_le (hx F) hxy,
      fun _ _ hx hy F ↦ F.toRLFilter.inf_mem (hx F) (hy F),
      fun _ _ hx hy F ↦ F.toRLFilter.mul_mem (hx F) (hy F)⟩,
     fun x y ↦ forall_congr' fun F ↦ F.isNormal x y⟩⟩
  bot_le F _ hx := hx F

/-- Membership criterion for an infimum of normal multiplicative $1$-filters. -/
@[simp, grind =]
lemma mem_sInf_iff {𝒮 : Set (NormalRLFilter A)} {x : A} : x ∈ sInf 𝒮 ↔ ∀ F ∈ 𝒮, x ∈ F := Iff.rfl

/-- The underlying set of the top normal filter `⊤ : NormalRLFilter A` is `Set.univ`. -/
@[simp, grind =]
lemma coe_top : ((⊤ : NormalRLFilter A) : Set A) = Set.univ := rfl

/-- Order comparison on `NormalRLFilter A` is inclusion of underlying subsets. -/
lemma le_def {F G : NormalRLFilter A} : F ≤ G ↔ (F : Set A) ⊆ (G : Set A) := Iff.rfl

/-- Membership criterion for the bottom normal filter `⊥ : NormalRLFilter A`. -/
@[simp, grind =]
lemma mem_bot_iff {x : A} : x ∈ (⊥ : NormalRLFilter A) ↔ ∀ F : NormalRLFilter A, x ∈ F := Iff.rfl

end NormalRLFilter

/-- A two-sided congruence of a residuated lattice `A` is a lattice congruence `θ` compatible with
multiplication `*`, left division `ldiv`, and right division `rdiv` in both arguments. -/
@[expose]
def IsRLCongruence (θ : Set (A × A)) : Prop :=
  IsLatticeCongruence θ ∧
    (∀ ⦃x₁ y₁ x₂ y₂ : A⦄, (x₁, y₁) ∈ θ → (x₂, y₂) ∈ θ → (x₁ * x₂, y₁ * y₂) ∈ θ) ∧
    (∀ ⦃x₁ y₁ x₂ y₂ : A⦄, (x₁, y₁) ∈ θ → (x₂, y₂) ∈ θ → (ldiv x₁ x₂, ldiv y₁ y₂) ∈ θ) ∧
    (∀ ⦃x₁ y₁ x₂ y₂ : A⦄, (x₁, y₁) ∈ θ → (x₂, y₂) ∈ θ → (rdiv x₁ x₂, rdiv y₁ y₂) ∈ θ)

/-- Definitional unfolding of `ResiduatedLattice.IsRLCongruence`. -/
@[simp, grind =]
lemma isRLCongruence_iff {θ : Set (A × A)} :
    IsRLCongruence θ ↔
      IsLatticeCongruence θ ∧
        (∀ ⦃x₁ y₁ x₂ y₂ : A⦄, (x₁, y₁) ∈ θ → (x₂, y₂) ∈ θ → (x₁ * x₂, y₁ * y₂) ∈ θ) ∧
        (∀ ⦃x₁ y₁ x₂ y₂ : A⦄, (x₁, y₁) ∈ θ → (x₂, y₂) ∈ θ → (ldiv x₁ x₂, ldiv y₁ y₂) ∈ θ) ∧
        (∀ ⦃x₁ y₁ x₂ y₂ : A⦄, (x₁, y₁) ∈ θ → (x₂, y₂) ∈ θ → (rdiv x₁ x₂, rdiv y₁ y₂) ∈ θ) :=
  Iff.rfl

variable (A) in
/-- The type $\mathrm{Con}\,\mathbf{A}$ of all two-sided congruences of a residuated lattice `A`,
ordered by set inclusion. -/
@[expose]
def RLCon : Type _ := {θ : Set (A × A) // IsRLCongruence θ}

namespace RLCon

variable (A) in
/-- Definitional expansion of `ResiduatedLattice.RLCon`. -/
lemma rlCon_def : RLCon A = {θ : Set (A × A) // IsRLCongruence θ} := rfl

/-- `SetLike` structure on `RLCon A` identifying a two-sided congruence with its set of pairs. -/
instance instSetLike : SetLike (RLCon A) (A × A) := ⟨Subtype.val, Subtype.val_injective⟩

/-- Two residuated lattice congruences are equal iff they contain the same pairs. -/
@[ext]
lemma ext {θ₁ θ₂ : RLCon A} (h : ∀ p : A × A, p ∈ θ₁ ↔ p ∈ θ₂) : θ₁ = θ₂ := SetLike.ext h

/-- Every bundled `RLCon A` satisfies `ResiduatedLattice.IsRLCongruence`. -/
lemma isRLCongruence (θ : RLCon A) : IsRLCongruence (θ : Set (A × A)) := θ.property

/-- Every bundled `RLCon A` satisfies `ResiduatedLattice.IsLatticeCongruence`. -/
lemma isLatticeCongruence (θ : RLCon A) : IsLatticeCongruence (θ : Set (A × A)) := θ.property.1

/-- Underlying Mathlib `LatticeCon A` of a residuated lattice congruence `θ : RLCon A`. -/
@[expose]
def toLatticeCon (θ : RLCon A) : LatticeCon A := θ.isLatticeCongruence.toLatticeCon

/-- Definitional expansion of the relation of `RLCon.toLatticeCon`. -/
lemma toLatticeCon_def (θ : RLCon A) : (θ.toLatticeCon : A → A → Prop) = fun x y ↦ (x, y) ∈ θ := rfl

/-- Pointwise evaluation of `RLCon.toLatticeCon`. -/
@[simp, grind =]
lemma toLatticeCon_apply (θ : RLCon A) (x y : A) : θ.toLatticeCon x y ↔ (x, y) ∈ θ := Iff.rfl

/-- Any intersection of a family of residuated lattice congruences is a residuated lattice
congruence. -/
lemma isRLCongruence_sInf_pred (P : RLCon A → Prop) :
    IsRLCongruence {p : A × A | ∀ θ : RLCon A, P θ → p ∈ θ} :=
  ⟨⟨sInf {c : LatticeCon A | ∃ θ : RLCon A, P θ ∧ c = θ.toLatticeCon},
    Set.ext fun ⟨_, _⟩ ↦ by
      simp only [Set.mem_ofPred_eq, LatticeCon.sInf_rel]
      exact ⟨fun h θ hP ↦ h _ ⟨θ, hP, rfl⟩, fun h _ ⟨θ, hP, hc⟩ ↦ hc ▸ h θ hP⟩⟩,
   fun _ _ _ _ h₁ h₂ θ hP ↦ θ.isRLCongruence.2.1 (h₁ θ hP) (h₂ θ hP),
   fun _ _ _ _ h₁ h₂ θ hP ↦ θ.isRLCongruence.2.2.1 (h₁ θ hP) (h₂ θ hP),
   fun _ _ _ _ h₁ h₂ θ hP ↦ θ.isRLCongruence.2.2.2 (h₁ θ hP) (h₂ θ hP)⟩

/-- Complete lattice structure on `RLCon A` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (RLCon A) where
  le θ₁ θ₂ := (θ₁ : Set (A × A)) ⊆ (θ₂ : Set (A × A))
  lt θ₁ θ₂ := (θ₁ : Set (A × A)) ⊆ (θ₂ : Set (A × A)) ∧ ¬ (θ₂ : Set (A × A)) ⊆ (θ₁ : Set (A × A))
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h := h₂ (h₁ h)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Set.Subset.antisymm h₁ h₂)
  inf θ₁ θ₂ := ⟨{p : A × A | ∀ θ : RLCon A, (θ = θ₁ ∨ θ = θ₂) → p ∈ θ},
    isRLCongruence_sInf_pred fun (θ : RLCon A) ↦ θ = θ₁ ∨ θ = θ₂⟩
  inf_le_left θ₁ _ _ h := h θ₁ (Or.inl rfl)
  inf_le_right _ θ₂ _ h := h θ₂ (Or.inr rfl)
  le_inf _ _ _ h₁ h₂ _ hp _ hθ := hθ.elim (fun e ↦ e ▸ h₁ hp) (fun e ↦ e ▸ h₂ hp)
  sup θ₁ θ₂ := ⟨{p : A × A | ∀ φ : RLCon A,
    ((θ₁ : Set (A × A)) ⊆ (φ : Set (A × A)) ∧ (θ₂ : Set (A × A)) ⊆ (φ : Set (A × A))) → p ∈ φ},
    isRLCongruence_sInf_pred fun (φ : RLCon A) ↦
      (θ₁ : Set (A × A)) ⊆ (φ : Set (A × A)) ∧ (θ₂ : Set (A × A)) ⊆ (φ : Set (A × A))⟩
  le_sup_left _ _ _ hp _ h := h.1 hp
  le_sup_right _ _ _ hp _ h := h.2 hp
  sup_le _ _ ψ h₁ h₂ _ hp := hp ψ ⟨h₁, h₂⟩
  sInf 𝒮 := ⟨{p : A × A | ∀ θ : RLCon A, θ ∈ 𝒮 → p ∈ θ}, isRLCongruence_sInf_pred (· ∈ 𝒮)⟩
  isGLB_sInf _ := ⟨fun _ hθ _ hp ↦ hp _ hθ, fun _ hψ _ hp _ hθ ↦ hψ hθ hp⟩
  sSup 𝒮 := ⟨{p : A × A | ∀ φ : RLCon A,
    (∀ θ ∈ 𝒮, (θ : Set (A × A)) ⊆ (φ : Set (A × A))) → p ∈ φ},
    isRLCongruence_sInf_pred fun (φ : RLCon A) ↦
      ∀ θ ∈ 𝒮, (θ : Set (A × A)) ⊆ (φ : Set (A × A))⟩
  isLUB_sSup _ := ⟨fun _ hθ _ hp _ hφ ↦ hφ _ hθ hp, fun ψ hψ _ hp ↦ hp ψ hψ⟩
  top := ⟨Set.univ, ⟨⟨⊤, Set.ext fun ⟨_, _⟩ ↦ by simp [LatticeCon.top_apply]⟩,
    fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial⟩⟩
  le_top _ _ _ := trivial
  bot := ⟨{p : A × A | ∀ θ : RLCon A, True → p ∈ θ},
    isRLCongruence_sInf_pred fun (_ : RLCon A) ↦ True⟩
  bot_le θ _ hp := hp θ trivial

/-- Order comparison on `RLCon A` is inclusion of underlying sets of pairs. -/
lemma le_def {θ₁ θ₂ : RLCon A} : θ₁ ≤ θ₂ ↔ (θ₁ : Set (A × A)) ⊆ (θ₂ : Set (A × A)) := Iff.rfl

/-- Membership criterion for an infimum of residuated lattice congruences. -/
@[simp, grind =]
lemma mem_sInf_iff {𝒮 : Set (RLCon A)} {p : A × A} : p ∈ sInf 𝒮 ↔ ∀ θ ∈ 𝒮, p ∈ θ := Iff.rfl

/-- The underlying set of pairs of the top congruence `⊤ : RLCon A` is `Set.univ`. -/
@[simp, grind =]
lemma coe_top : ((⊤ : RLCon A) : Set (A × A)) = Set.univ := rfl

end RLCon

end ResiduatedLattice

end FiltersAndCongruences

section FilterCongruenceIsomorphism

namespace ResiduatedLattice

variable {A : Type*} [ResiduatedLattice A]

/-- The left filter relation $\mathrm{L}\Theta(F) = \{(x, y) \in A \times A \mid x \backslash y \in
F \wedge y \backslash x \in F\}$ associated to a subset `F : Set A`. -/
@[expose]
def lThetaRel (F : Set A) : Set (A × A) := {p : A × A | ldiv p.1 p.2 ∈ F ∧ ldiv p.2 p.1 ∈ F}

/-- Definitional expansion of `ResiduatedLattice.lThetaRel`. -/
lemma lThetaRel_def (F : Set A) :
    lThetaRel F = {p : A × A | ldiv p.1 p.2 ∈ F ∧ ldiv p.2 p.1 ∈ F} := rfl

/-- Membership criterion for the left filter relation `lThetaRel F`. -/
@[simp, grind =]
lemma mem_lThetaRel {F : Set A} {x y : A} :
    (x, y) ∈ lThetaRel F ↔ ldiv x y ∈ F ∧ ldiv y x ∈ F := Iff.rfl

/-- The right filter relation $\mathrm{R}\Theta(F) = \{(x, y) \in A \times A \mid x / y \in F
\wedge y / x \in F\}$ associated to a subset `F : Set A`. -/
@[expose]
def rThetaRel (F : Set A) : Set (A × A) := {p : A × A | rdiv p.1 p.2 ∈ F ∧ rdiv p.2 p.1 ∈ F}

/-- Definitional expansion of `ResiduatedLattice.rThetaRel`. -/
lemma rThetaRel_def (F : Set A) :
    rThetaRel F = {p : A × A | rdiv p.1 p.2 ∈ F ∧ rdiv p.2 p.1 ∈ F} := rfl

/-- Membership criterion for the right filter relation `rThetaRel F`. -/
@[simp, grind =]
lemma mem_rThetaRel {F : Set A} {x y : A} :
    (x, y) ∈ rThetaRel F ↔ rdiv x y ∈ F ∧ rdiv y x ∈ F := Iff.rfl

/-- Quotient preorder characterization for `lThetaRel`:
$x \le_{\mathrm{L}\Theta(F)} y \iff x \backslash y \in F$ for any multiplicative $1$-filter $F$. -/
lemma leModCon_lThetaRel_iff (F : RLFilter A) (x y : A) :
    leModCon (lThetaRel (F : Set A)) x y ↔ ldiv x y ∈ F := by
  rw [leModCon_iff, mem_lThetaRel, sup_ldiv]
  exact ⟨fun h ↦ F.mem_of_le h.1 inf_le_left, fun h ↦
    ⟨F.inf_mem h (F.mem_of_le F.one_mem (one_le_ldiv_self y)),
     F.mem_of_le F.one_mem (one_le_ldiv_iff.mpr le_sup_right)⟩⟩

/-- Quotient preorder characterization for `rThetaRel`:
$x \le_{\mathrm{R}\Theta(F)} y \iff y / x \in F$ for any multiplicative $1$-filter $F$. -/
lemma leModCon_rThetaRel_iff (F : RLFilter A) (x y : A) :
    leModCon (rThetaRel (F : Set A)) x y ↔ rdiv y x ∈ F := by
  rw [leModCon_iff, mem_rThetaRel, rdiv_sup]
  exact ⟨fun h ↦ F.mem_of_le h.2 inf_le_left, fun h ↦
    ⟨F.mem_of_le F.one_mem (one_le_rdiv_iff.mpr le_sup_right),
     F.inf_mem h (F.mem_of_le F.one_mem (one_le_rdiv_self y))⟩⟩

/-- A multiplicative $1$-filter $F \in \mathrm{Fi}\,\mathbf{A}$ is normal if and only if
$\mathrm{L}\Theta(F) = \mathrm{R}\Theta(F)$. -/
theorem isNormalRLFilter_iff_lThetaRel_eq_rThetaRel (F : RLFilter A) :
    IsNormalRLFilter (F : Set A) ↔ lThetaRel (F : Set A) = rThetaRel (F : Set A) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨F.property, fun x y ↦ ?_⟩⟩
  · ext ⟨x, y⟩
    simp only [mem_lThetaRel, mem_rThetaRel, SetLike.mem_coe]
    rw [show (ldiv x y ∈ F ↔ rdiv y x ∈ F) from h.2 x y,
      show (ldiv y x ∈ F ↔ rdiv x y ∈ F) from h.2 y x, and_comm]
  · change ldiv x y ∈ F ↔ rdiv y x ∈ F
    rw [← leModCon_lThetaRel_iff F x y, ← leModCon_rThetaRel_iff F x y, h]

/-- The two-sided congruence $\Theta(F) = \mathrm{L}\Theta(F) = \mathrm{R}\Theta(F) \in
\mathrm{Con}\,\mathbf{A}$ associated to a normal multiplicative $1$-filter
$F \in \mathrm{NFi}\,\mathbf{A}$. -/
@[expose]
def cTheta (F : NormalRLFilter A) : RLCon A := ⟨lThetaRel (F : Set A), by
  let G := F.toRLFilter
  have hnorm : ∀ u v : A, ldiv u v ∈ F ↔ rdiv v u ∈ F := F.isNormal
  have hm : ∀ {x x' y y' : A}, ldiv x x' ∈ F → ldiv y y' ∈ F →
      ldiv (x ⊔ y) (x' ⊔ y') ∈ F ∧ ldiv (x ⊓ y) (x' ⊓ y') ∈ F := fun hx hy ↦
    ⟨by rw [sup_ldiv]
        exact G.inf_mem (G.mem_of_le hx (ldiv_mono_right _ le_sup_left))
          (G.mem_of_le hy (ldiv_mono_right _ le_sup_right)),
     by rw [ldiv_inf]
        exact G.inf_mem (G.mem_of_le hx (ldiv_anti_left inf_le_left _))
          (G.mem_of_le hy (ldiv_anti_left inf_le_right _))⟩
  let lc : LatticeCon A :=
    { r := fun x y ↦ (x, y) ∈ lThetaRel (F : Set A)
      iseqv := ⟨fun x ↦ ⟨G.mem_of_le G.one_mem (one_le_ldiv_self x),
        G.mem_of_le G.one_mem (one_le_ldiv_self x)⟩,
        fun h ↦ ⟨h.2, h.1⟩,
        fun h₁ h₂ ↦ ⟨G.mem_of_le (G.mul_mem h₁.1 h₂.1) (ldiv_mul_ldiv_le _ _ _),
          G.mem_of_le (G.mul_mem h₂.2 h₁.2) (ldiv_mul_ldiv_le _ _ _)⟩⟩
      inf := fun h₁ h₂ ↦ ⟨(hm h₁.1 h₂.1).2, (hm h₁.2 h₂.2).2⟩
      sup := fun h₁ h₂ ↦ ⟨(hm h₁.1 h₂.1).1, (hm h₁.2 h₂.2).1⟩ }
  have hlat : IsLatticeCongruence (lThetaRel (F : Set A)) := ⟨lc, rfl⟩
  have hmul : ∀ {x₁ y₁ x₂ y₂ : A}, ldiv x₁ y₁ ∈ F → ldiv x₂ y₂ ∈ F →
      ldiv (x₁ * x₂) (y₁ * y₂) ∈ F := fun {x₁ y₁ x₂ y₂} h₁ h₂ ↦ by
    have hl : ldiv (y₁ * x₂) (y₁ * y₂) ∈ F := G.mem_of_le h₂ (le_ldiv_iff.mpr
      (mul_assoc y₁ x₂ (ldiv x₂ y₂) ▸ mul_le_mul_left (mul_ldiv_le x₂ y₂) y₁))
    have hr : ldiv (x₁ * x₂) (y₁ * x₂) ∈ F := (hnorm _ _).mpr (G.mem_of_le ((hnorm _ _).mp h₁)
      (le_rdiv_iff.mpr (mul_assoc (rdiv y₁ x₁) x₁ x₂ ▸ mul_le_mul_right (rdiv_mul_le x₁ y₁) x₂)))
    exact G.mem_of_le (G.mul_mem hr hl) (ldiv_mul_ldiv_le _ _ _)
  have hldiv : ∀ {x₁ y₁ x₂ y₂ : A}, ldiv y₁ x₁ ∈ F → ldiv x₂ y₂ ∈ F →
      ldiv (ldiv x₁ x₂) (ldiv y₁ y₂) ∈ F := fun {x₁ y₁ x₂ y₂} h₁ h₂ ↦ by
    have hl : ldiv (ldiv y₁ x₂) (ldiv y₁ y₂) ∈ F :=
      G.mem_of_le h₂ (le_ldiv_iff.mpr (ldiv_mul_ldiv_le y₁ x₂ y₂))
    have hr : ldiv (ldiv x₁ x₂) (ldiv y₁ x₂) ∈ F :=
      (hnorm _ _).mpr (G.mem_of_le h₁ (le_rdiv_iff.mpr (ldiv_mul_ldiv_le y₁ x₁ x₂)))
    exact G.mem_of_le (G.mul_mem hr hl) (ldiv_mul_ldiv_le _ _ _)
  have hrdiv : ∀ {x₁ y₁ x₂ y₂ : A}, ldiv x₁ y₁ ∈ F → ldiv y₂ x₂ ∈ F →
      ldiv (rdiv x₁ x₂) (rdiv y₁ y₂) ∈ F := fun {x₁ y₁ x₂ y₂} h₁ h₂ ↦ by
    have hl : ldiv (rdiv x₁ x₂) (rdiv y₁ x₂) ∈ F :=
      (hnorm _ _).mpr (G.mem_of_le ((hnorm _ _).mp h₁)
        (le_rdiv_iff.mpr (rdiv_mul_rdiv_le x₂ x₁ y₁)))
    have hr : ldiv (rdiv y₁ x₂) (rdiv y₁ y₂) ∈ F :=
      G.mem_of_le ((hnorm _ _).mp h₂) (le_ldiv_iff.mpr (rdiv_mul_rdiv_le y₂ x₂ y₁))
    exact G.mem_of_le (G.mul_mem hl hr) (ldiv_mul_ldiv_le _ _ _)
  exact ⟨hlat, fun _ _ _ _ h₁ h₂ ↦ ⟨hmul h₁.1 h₂.1, hmul h₁.2 h₂.2⟩,
    fun _ _ _ _ h₁ h₂ ↦ ⟨hldiv h₁.2 h₂.1, hldiv h₁.1 h₂.2⟩,
    fun _ _ _ _ h₁ h₂ ↦ ⟨hrdiv h₁.1 h₂.2, hrdiv h₁.2 h₂.1⟩⟩⟩

/-- Definitional expansion of the underlying relation of `ResiduatedLattice.cTheta`. -/
lemma cTheta_def (F : NormalRLFilter A) : (cTheta F : Set (A × A)) = lThetaRel (F : Set A) := rfl

/-- Membership criterion for `ResiduatedLattice.cTheta F`. -/
@[simp, grind =]
lemma mem_cTheta_iff {F : NormalRLFilter A} {x y : A} :
    (x, y) ∈ cTheta F ↔ ldiv x y ∈ F ∧ ldiv y x ∈ F := Iff.rfl

/-- Left multiplication preserves the quotient preorder induced by a residuated lattice
congruence. -/
lemma RLCon.mul_left_leModCon (θ : RLCon A) (a : A) {x y : A}
    (h : leModCon (θ : Set (A × A)) x y) : leModCon (θ : Set (A × A)) (a * x) (a * y) := by
  simpa [leModCon_iff, mul_sup] using θ.isRLCongruence.2.1 (θ.isLatticeCongruence.refl a) h

/-- Right multiplication preserves the quotient preorder induced by a residuated lattice
congruence. -/
lemma RLCon.mul_right_leModCon (θ : RLCon A) (a : A) {x y : A}
    (h : leModCon (θ : Set (A × A)) x y) : leModCon (θ : Set (A × A)) (x * a) (y * a) := by
  simpa [leModCon_iff, sup_mul] using θ.isRLCongruence.2.1 h (θ.isLatticeCongruence.refl a)

/-- Left division in its second argument preserves the quotient preorder induced by a residuated
lattice congruence. -/
lemma RLCon.ldiv_right_leModCon (θ : RLCon A) (a : A) {x y : A}
    (h : leModCon (θ : Set (A × A)) x y) : leModCon (θ : Set (A × A)) (ldiv a x) (ldiv a y) := by
  rw [θ.isLatticeCongruence.leModCon_iff_inf] at h ⊢
  simpa [ldiv_inf] using θ.isRLCongruence.2.2.1 (θ.isLatticeCongruence.refl a) h

/-- Right division in its first argument preserves the quotient preorder induced by a residuated
lattice congruence. -/
lemma RLCon.rdiv_left_leModCon (θ : RLCon A) (a : A) {x y : A}
    (h : leModCon (θ : Set (A × A)) x y) : leModCon (θ : Set (A × A)) (rdiv x a) (rdiv y a) := by
  rw [θ.isLatticeCongruence.leModCon_iff_inf] at h ⊢
  simpa [rdiv_inf] using θ.isRLCongruence.2.2.2 h (θ.isLatticeCongruence.refl a)

/-- For a residuated lattice congruence $\theta$,
$1 \le_\theta x \backslash y \iff x \le_\theta y$. -/
lemma RLCon.ldiv_mem_upOne_iff (θ : RLCon A) (x y : A) :
    leModCon (θ : Set (A × A)) 1 (ldiv x y) ↔ leModCon (θ : Set (A × A)) x y :=
  ⟨fun h ↦ by
     have h1 := θ.mul_left_leModCon x h; rw [mul_one] at h1
     exact θ.isLatticeCongruence.leModCon_trans h1
       (θ.isLatticeCongruence.leModCon_of_le (mul_ldiv_le x y)),
   fun h ↦ θ.isLatticeCongruence.leModCon_trans
     (θ.isLatticeCongruence.leModCon_of_le (one_le_ldiv_self x)) (θ.ldiv_right_leModCon x h)⟩

/-- Bundled normal filter $\uparrow_\theta 1 \in \mathrm{NFi}\,\mathbf{A}$ associated to a
two-sided congruence $\theta \in \mathrm{Con}\,\mathbf{A}$. -/
@[expose]
def upOneOfRLCon (θ : RLCon A) : NormalRLFilter A where
  val := {a : A | leModCon (θ : Set (A × A)) 1 a}
  property := by
    have hlat := θ.isLatticeCongruence
    refine ⟨⟨hlat.leModCon_of_le le_rfl,
      fun _ _ hx hxy ↦ hlat.leModCon_trans hx (hlat.leModCon_of_le hxy),
      fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_⟩,
      fun x y ↦ (θ.ldiv_mem_upOne_iff x y).trans ⟨fun h ↦ hlat.leModCon_trans
        (hlat.leModCon_of_le (one_le_rdiv_self x)) (θ.rdiv_left_leModCon x h),
        fun h ↦ by
          have h1 := θ.mul_right_leModCon x h; rw [one_mul] at h1
          exact hlat.leModCon_trans h1 (hlat.leModCon_of_le (rdiv_mul_le x y))⟩⟩
    · change leModCon (θ : Set (A × A)) 1 x at hx
      change leModCon (θ : Set (A × A)) 1 y at hy
      change leModCon (θ : Set (A × A)) 1 (x ⊓ y)
      rw [hlat.leModCon_iff_inf] at hx hy ⊢
      have h1 := hlat.inf_compat hx hy
      rwa [inf_idem, inf_inf_self_left 1 x y] at h1
    · have h1 := θ.mul_left_leModCon x hy; rw [mul_one] at h1
      exact hlat.leModCon_trans hx h1

/-- Definitional expansion of the underlying set of `ResiduatedLattice.upOneOfRLCon`. -/
lemma upOneOfRLCon_def (θ : RLCon A) :
    (upOneOfRLCon θ : Set A) = {a : A | leModCon (θ : Set (A × A)) 1 a} := rfl

/-- Membership criterion for `ResiduatedLattice.upOneOfRLCon θ`. -/
@[simp, grind =]
lemma mem_upOneOfRLCon_iff {θ : RLCon A} {a : A} :
    a ∈ upOneOfRLCon θ ↔ leModCon (θ : Set (A × A)) 1 a := Iff.rfl

/-- Left-inverse identity for the normal filter–congruence correspondence:
$\uparrow_{\Theta(F)} 1 = F$. -/
@[simp, grind =]
theorem upOneOfRLCon_cTheta (F : NormalRLFilter A) : upOneOfRLCon (cTheta F) = F := by
  ext a; rw [mem_upOneOfRLCon_iff]
  exact (leModCon_lThetaRel_iff F.toRLFilter 1 a).trans (by simp [ldiv_one_left])

/-- Right-inverse identity for the normal filter–congruence correspondence:
$\Theta(\uparrow_\theta 1) = \theta$. -/
@[simp, grind =]
theorem cTheta_upOneOfRLCon (θ : RLCon A) : cTheta (upOneOfRLCon θ) = θ := by
  ext ⟨x, y⟩
  rw [mem_cTheta_iff, mem_upOneOfRLCon_iff, mem_upOneOfRLCon_iff, θ.ldiv_mem_upOne_iff,
    θ.ldiv_mem_upOne_iff]
  exact θ.isLatticeCongruence.mem_iff_leModCon_and_leModCon.symm

/-- Order isomorphism $\Theta : \mathrm{NFi}\,\mathbf{A} \simeq_o \mathrm{Con}\,\mathbf{A}$ with
inverse $\theta \mapsto \uparrow_\theta 1$. -/
@[expose]
def cThetaOrderIso : NormalRLFilter A ≃o RLCon A where
  toFun := cTheta
  invFun := upOneOfRLCon
  left_inv := upOneOfRLCon_cTheta
  right_inv := cTheta_upOneOfRLCon
  map_rel_iff' {F G} := ⟨fun h a ha ↦ by
    rw [← upOneOfRLCon_cTheta F] at ha; rw [← upOneOfRLCon_cTheta G]; exact h ha,
    fun h _ hp ↦ ⟨h hp.1, h hp.2⟩⟩

/-- Definitional expansion of the forward map of `ResiduatedLattice.cThetaOrderIso`. -/
lemma cThetaOrderIso_def : (cThetaOrderIso : NormalRLFilter A → RLCon A) = cTheta := rfl

/-- Forward evaluation of `ResiduatedLattice.cThetaOrderIso`. -/
@[simp, grind =]
theorem cThetaOrderIso_apply (F : NormalRLFilter A) : cThetaOrderIso F = cTheta F := rfl

/-- Inverse evaluation of `ResiduatedLattice.cThetaOrderIso`. -/
@[simp, grind =]
theorem cThetaOrderIso_symm_apply (θ : RLCon A) : cThetaOrderIso.symm θ = upOneOfRLCon θ := rfl

end ResiduatedLattice

end FilterCongruenceIsomorphism

section QuotientResiduatedLattice

namespace ResiduatedLattice

variable {A : Type*} [ResiduatedLattice A]

/-- The quotient residuated lattice $A / \theta$ modulo a two-sided congruence
$\theta \in \mathrm{Con}\,\mathbf{A}$. -/
@[expose]
def QuotientRL (θ : RLCon A) : Type _ := Quotient θ.isLatticeCongruence.toSetoid

namespace QuotientRL

variable (θ : RLCon A)

/-- Definitional expansion of `ResiduatedLattice.QuotientRL`. -/
lemma quotientRL_def : QuotientRL θ = Quotient θ.isLatticeCongruence.toSetoid := rfl

/-- Canonical quotient projection $x \mapsto [x]_\theta$ from `A` onto `QuotientRL θ`. -/
@[expose]
def mk (x : A) : QuotientRL θ := Quotient.mk θ.isLatticeCongruence.toSetoid x

/-- Definitional expansion of `QuotientRL.mk`. -/
lemma mk_def (x : A) : mk θ x = Quotient.mk θ.isLatticeCongruence.toSetoid x := rfl

/-- Equality criterion in `QuotientRL θ`: $[x]_\theta = [y]_\theta \iff (x, y) \in \theta$. -/
@[simp, grind =]
lemma mk_eq_mk_iff {x y : A} : mk θ x = mk θ y ↔ (x, y) ∈ θ := Quotient.eq

/-- Quotient order relation on `QuotientRL θ`. -/
@[expose]
def quotLE (u v : QuotientRL θ) : Prop :=
  Quotient.lift₂ (fun x y ↦ leModCon (θ : Set (A × A)) x y)
    (fun _ _ _ _ hx hy ↦ propext
      ⟨fun h ↦ θ.isLatticeCongruence.trans
        (θ.isLatticeCongruence.symm (θ.isLatticeCongruence.sup_compat hx hy))
        (θ.isLatticeCongruence.trans h hy),
       fun h ↦ θ.isLatticeCongruence.trans (θ.isLatticeCongruence.sup_compat hx hy)
        (θ.isLatticeCongruence.trans h (θ.isLatticeCongruence.symm hy))⟩) u v

/-- Definitional expansion of `QuotientRL.quotLE`. -/
lemma quotLE_def (u v : QuotientRL θ) : quotLE θ u v =
    Quotient.lift₂ (fun x y ↦ leModCon (θ : Set (A × A)) x y)
      (fun _ _ _ _ hx hy ↦ propext ⟨fun h ↦ θ.isLatticeCongruence.trans
        (θ.isLatticeCongruence.symm (θ.isLatticeCongruence.sup_compat hx hy))
        (θ.isLatticeCongruence.trans h hy), fun h ↦ θ.isLatticeCongruence.trans
        (θ.isLatticeCongruence.sup_compat hx hy)
        (θ.isLatticeCongruence.trans h (θ.isLatticeCongruence.symm hy))⟩) u v := rfl

/-- Residuated lattice structure on the quotient `QuotientRL θ` modulo a two-sided congruence
$\theta \in \mathrm{Con}\,\mathbf{A}$. -/
instance instResiduatedLattice : ResiduatedLattice (QuotientRL θ) where
  sup := Quotient.map₂ (· ⊔ ·) fun _ _ h₁ _ _ h₂ ↦ θ.isLatticeCongruence.sup_compat h₁ h₂
  inf := Quotient.map₂ (· ⊓ ·) fun _ _ h₁ _ _ h₂ ↦ θ.isLatticeCongruence.inf_compat h₁ h₂
  le := quotLE θ
  lt u v := quotLE θ u v ∧ ¬ quotLE θ v u
  le_refl := Quotient.ind fun _ ↦ θ.isLatticeCongruence.leModCon_of_le le_rfl
  le_trans := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ h₁ h₂ ↦
    θ.isLatticeCongruence.leModCon_trans h₁ h₂
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm := Quotient.ind₂ fun _ _ h₁ h₂ ↦
    Quotient.sound (θ.isLatticeCongruence.mem_iff_leModCon_and_leModCon.mpr ⟨h₁, h₂⟩)
  le_sup_left := Quotient.ind₂ fun _ _ ↦ θ.isLatticeCongruence.leModCon_of_le le_sup_left
  le_sup_right := Quotient.ind₂ fun _ _ ↦ θ.isLatticeCongruence.leModCon_of_le le_sup_right
  sup_le := Quotient.ind₂ fun x y ↦ Quotient.ind fun z hxz hyz ↦ by
    have h1 : (x ⊔ z ⊔ (y ⊔ z), z ⊔ z) ∈ θ := θ.isLatticeCongruence.sup_compat hxz hyz
    have h_eq : x ⊔ z ⊔ (y ⊔ z) = x ⊔ y ⊔ z := by
      rw [sup_assoc, ← sup_assoc z y z, sup_comm z y, sup_assoc, sup_idem, ← sup_assoc]
    rwa [h_eq, sup_idem] at h1
  inf_le_left := Quotient.ind₂ fun _ _ ↦ θ.isLatticeCongruence.leModCon_of_le inf_le_left
  inf_le_right := Quotient.ind₂ fun _ _ ↦ θ.isLatticeCongruence.leModCon_of_le inf_le_right
  le_inf := Quotient.ind₂ fun x y ↦ Quotient.ind fun z hxy hxz ↦ by
    change leModCon (θ : Set (A × A)) x y at hxy
    change leModCon (θ : Set (A × A)) x z at hxz
    change leModCon (θ : Set (A × A)) x (y ⊓ z)
    rw [θ.isLatticeCongruence.leModCon_iff_inf] at *
    have h1 := θ.isLatticeCongruence.inf_compat hxy hxz
    rwa [inf_idem, inf_inf_self_left x y z] at h1
  mul := Quotient.map₂ (· * ·) fun _ _ h₁ _ _ h₂ ↦ θ.isRLCongruence.2.1 h₁ h₂
  one := mk θ 1
  mul_assoc := Quotient.ind₂ fun x y ↦ Quotient.ind fun z ↦ Quotient.sound (by
    change (x * y * z, x * (y * z)) ∈ θ; rw [mul_assoc]; exact θ.isLatticeCongruence.refl _)
  one_mul := Quotient.ind fun x ↦
    Quotient.sound (by change (1 * x, x) ∈ θ; rw [one_mul]; exact θ.isLatticeCongruence.refl _)
  mul_one := Quotient.ind fun x ↦
    Quotient.sound (by change (x * 1, x) ∈ θ; rw [mul_one]; exact θ.isLatticeCongruence.refl _)
  ldiv := Quotient.map₂ ldiv fun _ _ h₁ _ _ h₂ ↦ θ.isRLCongruence.2.2.1 h₁ h₂
  rdiv := Quotient.map₂ rdiv fun _ _ h₁ _ _ h₂ ↦ θ.isRLCongruence.2.2.2 h₁ h₂
  mul_le_iff_le_rdiv := Quotient.ind₂ fun x y ↦ Quotient.ind fun z ↦
    ⟨fun h ↦ θ.isLatticeCongruence.leModCon_trans
      (θ.isLatticeCongruence.leModCon_of_le (le_rdiv_mul x y)) (θ.rdiv_left_leModCon y h),
     fun h ↦ θ.isLatticeCongruence.leModCon_trans (θ.mul_right_leModCon y h)
      (θ.isLatticeCongruence.leModCon_of_le (rdiv_mul_le y z))⟩
  mul_le_iff_le_ldiv := Quotient.ind₂ fun x y ↦ Quotient.ind fun z ↦
    ⟨fun h ↦ θ.isLatticeCongruence.leModCon_trans
      (θ.isLatticeCongruence.leModCon_of_le (le_ldiv_mul x y)) (θ.ldiv_right_leModCon x h),
     fun h ↦ θ.isLatticeCongruence.leModCon_trans (θ.mul_left_leModCon x h)
      (θ.isLatticeCongruence.leModCon_of_le (mul_ldiv_le x z))⟩

/-- Order comparison in `QuotientRL θ`: $[x]_\theta \le [y]_\theta \iff x \le_\theta y$. -/
@[simp, grind =]
lemma mk_le_mk_iff {x y : A} : mk θ x ≤ mk θ y ↔ leModCon (θ : Set (A × A)) x y := Iff.rfl

/-- The quotient projection `QuotientRL.mk θ` preserves binary joins. -/
@[simp, grind =]
theorem mk_sup (x y : A) : mk θ (x ⊔ y) = mk θ x ⊔ mk θ y := rfl

/-- The quotient projection `QuotientRL.mk θ` preserves binary meets. -/
@[simp, grind =]
theorem mk_inf (x y : A) : mk θ (x ⊓ y) = mk θ x ⊓ mk θ y := rfl

/-- The quotient projection `QuotientRL.mk θ` preserves monoidal multiplication. -/
@[simp, grind =]
theorem mk_mul (x y : A) : mk θ (x * y) = mk θ x * mk θ y := rfl

/-- The quotient projection `QuotientRL.mk θ` preserves the monoidal unit `1`. -/
@[simp, grind =]
theorem mk_one : mk θ (1 : A) = 1 := rfl

/-- The quotient projection `QuotientRL.mk θ` preserves left division. -/
@[simp, grind =]
theorem mk_ldiv (x y : A) : mk θ (ldiv x y) = ldiv (mk θ x) (mk θ y) := rfl

/-- The quotient projection `QuotientRL.mk θ` preserves right division. -/
@[simp, grind =]
theorem mk_rdiv (x y : A) : mk θ (rdiv x y) = rdiv (mk θ x) (mk θ y) := rfl

/-- The quotient projection `QuotientRL.mk θ` bundled as a `PointedLatticeHom`. -/
@[expose]
def mkPointedLatticeHom : PointedLatticeHom A (QuotientRL θ) :=
  PointedLatticeHom.mk (mk θ) ⟨mk_sup θ, mk_inf θ, mk_one θ⟩

/-- Definitional expansion of the underlying map of `QuotientRL.mkPointedLatticeHom`. -/
lemma mkPointedLatticeHom_def : (mkPointedLatticeHom θ : A → QuotientRL θ) = mk θ := rfl

/-- Pointwise evaluation of `QuotientRL.mkPointedLatticeHom`. -/
@[simp, grind =]
lemma mkPointedLatticeHom_apply (x : A) : mkPointedLatticeHom θ x = mk θ x := rfl

end QuotientRL

end ResiduatedLattice

end QuotientResiduatedLattice

section CongruenceWitnesses

namespace ResiduatedLattice

/-- The non-negative cone $\{x \in \mathrm{IntRL} \mid 0 \le x\}$ of `IntRL`, forming a proper
normal multiplicative $1$-filter. -/
@[expose]
def nonnegSetIntRL : Set IntRL := {x : IntRL | 0 ≤ x.val}

/-- Definitional expansion of `ResiduatedLattice.nonnegSetIntRL`. -/
lemma nonnegSetIntRL_def : nonnegSetIntRL = {x : IntRL | 0 ≤ x.val} := rfl

/-- Membership criterion for `ResiduatedLattice.nonnegSetIntRL`. -/
@[simp, grind =]
lemma mem_nonnegSetIntRL_iff {x : IntRL} : x ∈ nonnegSetIntRL ↔ 0 ≤ x.val := Iff.rfl

/-- `nonnegSetIntRL` is a multiplicative $1$-filter on `IntRL`. -/
theorem isMultiplicativeOneFilter_nonnegSetIntRL : IsMultiplicativeOneFilter nonnegSetIntRL :=
  ⟨by simp, fun _ _ hx hxy ↦ le_trans hx hxy,
   fun _ _ hx hy ↦ by simp only [mem_nonnegSetIntRL_iff, IntRL.val_inf] at *; exact le_inf hx hy,
   fun x y hx hy ↦ by simp only [mem_nonnegSetIntRL_iff, IntRL.val_mul] at *; omega⟩

/-- `nonnegSetIntRL` is a normal multiplicative $1$-filter on `IntRL`. -/
theorem isNormalRLFilter_nonnegSetIntRL : IsNormalRLFilter nonnegSetIntRL :=
  IntRL.isComm.isNormalRLFilter_of_isMultiplicativeOneFilter
    isMultiplicativeOneFilter_nonnegSetIntRL

/-- Non-vacuity witness for `IsRLCongruence` on `IntRL`. -/
theorem isRLCongruence_lThetaRel_nonnegSetIntRL : IsRLCongruence (lThetaRel nonnegSetIntRL) :=
  (cTheta ⟨nonnegSetIntRL, isNormalRLFilter_nonnegSetIntRL⟩).isRLCongruence

/-- Non-vacuity witness for `IsLatticeCongruence` on `IntRL`. -/
theorem isLatticeCongruence_lThetaRel_nonnegSetIntRL :
    IsLatticeCongruence (lThetaRel nonnegSetIntRL) := isRLCongruence_lThetaRel_nonnegSetIntRL.1

/-- Non-tautology witness: the empty set on `IntRL` is not a multiplicative $1$-filter. -/
theorem not_isMultiplicativeOneFilter_empty_intRL : ¬ IsMultiplicativeOneFilter (∅ : Set IntRL) :=
  fun h ↦ h.1

/-- Non-tautology witness: the empty set on `IntRL` is not a normal filter. -/
theorem not_isNormalRLFilter_empty_intRL : ¬ IsNormalRLFilter (∅ : Set IntRL) := fun h ↦ h.1.1

/-- Non-tautology witness: the empty relation on `ℤ` is not a lattice congruence. -/
theorem not_isLatticeCongruence_empty_int : ¬ IsLatticeCongruence (∅ : Set (ℤ × ℤ)) :=
  fun h ↦ h.refl 0

/-- Non-tautology witness: the empty relation on `IntRL` is not a residuated lattice congruence. -/
theorem not_isRLCongruence_empty_intRL : ¬ IsRLCongruence (∅ : Set (IntRL × IntRL)) :=
  fun h ↦ h.1.refl 1

namespace NormalRLFilter

/-- `NormalRLFilter IntRL` is nontrivial, witnessed by `⊥ ≠ ⊤`. -/
scoped instance instNontrivialIntRL : Nontrivial (NormalRLFilter IntRL) :=
  ⟨⊥, ⊤, fun h ↦ by
    have hmem : (⟨-1⟩ : IntRL) ∈ (⊥ : NormalRLFilter IntRL) := h.symm ▸ trivial
    have hle : 0 ≤ (-1 : ℤ) :=
      mem_nonnegSetIntRL_iff.mp (hmem ⟨nonnegSetIntRL, isNormalRLFilter_nonnegSetIntRL⟩)
    exact absurd hle (by decide)⟩

end NormalRLFilter

namespace RLCon

open scoped NormalRLFilter in
/-- `RLCon IntRL` is nontrivial, induced from `NormalRLFilter IntRL` via `cThetaOrderIso`. -/
scoped instance instNontrivialIntRL : Nontrivial (RLCon IntRL) :=
  cThetaOrderIso.toEquiv.injective.nontrivial

end RLCon

end ResiduatedLattice

end CongruenceWitnesses
