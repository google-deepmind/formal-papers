module

public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic
public import PaperLib.GroupTheory.ExteriorPower.NonabelianSquare
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Non-Abelian Tensor Square Modulo $q$: Presentation and Structural Identities

This module develops the presentation, universal property, functoriality, conjugation action,
canonical boundary homomorphism $\eta_{\mathrm{pre}} : G \otimes^q G \to_* G$, central normal
subgroups $\nabla^q(G)$ and $\Delta^q(G)$, and crossed-module structure of the **non-abelian
tensor square modulo $q$** (`NonabelianTensorSquareMod q G`) for an arbitrary group $G$ and
$q \in \mathbb{N}$.

## Main declarations

- `nonabelianTensorModRelSet`, `nonabelianTensorModRelSubgroup`, `NonabelianTensorSquareMod`,
  `mkTensorModHom`, `tensorMod`, `diagMod`: presentation of $G \otimes^q G$ with generators
  $g \otimes^q h$ and $\{g\}$.
- `IsTensorModHom`, `liftTensorMod`, `tensorMod_hom_ext`, `tensorSquareMod_subgroup_eq_top`:
  universal property and subgroup-generation principle.
- `mapTensorMod`, `mapEquivTensorMod`, `conjAutTensorMod`,
  `instMulDistribMulActionTensorSquareMod`, `etaPre`: functoriality, conjugation action, and
  boundary map $\eta_{\mathrm{pre}}$.
- `nablaMod`, `deltaMod`, `tensorMod_peiffer`, `tensorMod_commutator_right`,
  `tensorMod_commutator_left`, `tensorMod_commutator_self`, `nablaMod_le_center`,
  `deltaMod_le_nablaMod`, `exponent_nablaMod_dvd`, `symmProdHom`,
  `tensorMod_commutator_mem_eq_one`, `diagMod_mul_of_odd_of_commute`, `smul_diagMod_eq`,
  `instIsCrossedModuleEtaPre`: structural identities and crossed-module structure on
  `etaPre q G`.

## References

* Ammu E. Antony, Sathasivam K, Viji Z. Thomas, *Invariance of Schur multiplier, Bogomolov
  multiplier and the minimal number of generators under a variant of isoclinism*,
  arXiv:2207.06005 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Group.NonabelianTensorMod

open PaperLib
open scoped commutatorElement

section Presentation

/-- Generating set of relators in $\mathrm{FreeGroup}((G \times G) \oplus G)$ defining
`NonabelianTensorSquareMod q G`. -/
def nonabelianTensorModRelSet (q : ℕ) (G : Type*) [Group G] :
    Set (FreeGroup ((G × G) ⊕ G)) :=
  {x | ∃ g g₁ h : G, x = FreeGroup.of (Sum.inl (g * g₁, h)) *
    (FreeGroup.of (Sum.inl (g * g₁ * g⁻¹, g * h * g⁻¹)) * FreeGroup.of (Sum.inl (g, h)))⁻¹} ∪
  {x | ∃ g h h₁ : G, x = FreeGroup.of (Sum.inl (g, h * h₁)) *
    (FreeGroup.of (Sum.inl (g, h)) * FreeGroup.of (Sum.inl (h * g * h⁻¹, h * h₁ * h⁻¹)))⁻¹} ∪
  {x | ∃ g g₁ h₁ : G, x = FreeGroup.of (Sum.inr g) * FreeGroup.of (Sum.inl (g₁, h₁)) *
    (FreeGroup.of (Sum.inr g))⁻¹ *
    (FreeGroup.of (Sum.inl (g ^ q * g₁ * (g ^ q)⁻¹, g ^ q * h₁ * (g ^ q)⁻¹)))⁻¹} ∪
  {x | ∃ g g₁ : G, x = FreeGroup.of (Sum.inr (g * g₁)) * (FreeGroup.of (Sum.inr g) *
    ((List.range (q - 1)).map fun j : ℕ ↦ FreeGroup.of (Sum.inl (g⁻¹,
      (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
        (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1)))).prod *
    FreeGroup.of (Sum.inr g₁))⁻¹} ∪
  {x | ∃ g g₁ : G, x = ⁅FreeGroup.of (Sum.inr g : (G × G) ⊕ G),
    FreeGroup.of (Sum.inr g₁ : (G × G) ⊕ G)⁆ * (FreeGroup.of (Sum.inl (g ^ q, g₁ ^ q)))⁻¹} ∪
  {x | ∃ g h : G, x = FreeGroup.of (Sum.inr ⁅g, h⁆) * (FreeGroup.of (Sum.inl (g, h)) ^ q)⁻¹} ∪
  {x | q = 0 ∧ ∃ g : G, x = FreeGroup.of (Sum.inr g)}

/-- Definitional unfolding equality for `nonabelianTensorModRelSet`. -/
lemma nonabelianTensorModRelSet_def (q : ℕ) (G : Type*) [Group G] :
    nonabelianTensorModRelSet q G =
      {x | ∃ g g₁ h : G, x = FreeGroup.of (Sum.inl (g * g₁, h)) *
        (FreeGroup.of (Sum.inl (g * g₁ * g⁻¹, g * h * g⁻¹)) * FreeGroup.of (Sum.inl (g, h)))⁻¹} ∪
      {x | ∃ g h h₁ : G, x = FreeGroup.of (Sum.inl (g, h * h₁)) *
        (FreeGroup.of (Sum.inl (g, h)) * FreeGroup.of (Sum.inl (h * g * h⁻¹, h * h₁ * h⁻¹)))⁻¹} ∪
      {x | ∃ g g₁ h₁ : G, x = FreeGroup.of (Sum.inr g) * FreeGroup.of (Sum.inl (g₁, h₁)) *
        (FreeGroup.of (Sum.inr g))⁻¹ *
        (FreeGroup.of (Sum.inl (g ^ q * g₁ * (g ^ q)⁻¹, g ^ q * h₁ * (g ^ q)⁻¹)))⁻¹} ∪
      {x | ∃ g g₁ : G, x = FreeGroup.of (Sum.inr (g * g₁)) * (FreeGroup.of (Sum.inr g) *
        ((List.range (q - 1)).map fun j : ℕ ↦ FreeGroup.of (Sum.inl (g⁻¹,
          (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
            (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1)))).prod *
        FreeGroup.of (Sum.inr g₁))⁻¹} ∪
      {x | ∃ g g₁ : G, x = ⁅FreeGroup.of (Sum.inr g : (G × G) ⊕ G),
        FreeGroup.of (Sum.inr g₁ : (G × G) ⊕ G)⁆ * (FreeGroup.of (Sum.inl (g ^ q, g₁ ^ q)))⁻¹} ∪
      {x | ∃ g h : G, x = FreeGroup.of (Sum.inr ⁅g, h⁆) * (FreeGroup.of (Sum.inl (g, h)) ^ q)⁻¹} ∪
      {x | q = 0 ∧ ∃ g : G, x = FreeGroup.of (Sum.inr g)} :=
  rfl

/-- Membership characterization for `nonabelianTensorModRelSet q G`. -/
theorem mem_nonabelianTensorModRelSet_iff {q : ℕ} {G : Type*} [Group G]
    {x : FreeGroup ((G × G) ⊕ G)} :
    x ∈ nonabelianTensorModRelSet q G ↔
      (∃ g g₁ h : G, x = FreeGroup.of (Sum.inl (g * g₁, h)) *
        (FreeGroup.of (Sum.inl (g * g₁ * g⁻¹, g * h * g⁻¹)) * FreeGroup.of (Sum.inl (g, h)))⁻¹) ∨
      (∃ g h h₁ : G, x = FreeGroup.of (Sum.inl (g, h * h₁)) *
        (FreeGroup.of (Sum.inl (g, h)) * FreeGroup.of (Sum.inl (h * g * h⁻¹, h * h₁ * h⁻¹)))⁻¹) ∨
      (∃ g g₁ h₁ : G, x = FreeGroup.of (Sum.inr g) * FreeGroup.of (Sum.inl (g₁, h₁)) *
        (FreeGroup.of (Sum.inr g))⁻¹ *
        (FreeGroup.of (Sum.inl (g ^ q * g₁ * (g ^ q)⁻¹, g ^ q * h₁ * (g ^ q)⁻¹)))⁻¹) ∨
      (∃ g g₁ : G, x = FreeGroup.of (Sum.inr (g * g₁)) * (FreeGroup.of (Sum.inr g) *
        ((List.range (q - 1)).map fun j : ℕ ↦ FreeGroup.of (Sum.inl (g⁻¹,
          (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
            (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1)))).prod *
        FreeGroup.of (Sum.inr g₁))⁻¹) ∨
      (∃ g g₁ : G, x = ⁅FreeGroup.of (Sum.inr g : (G × G) ⊕ G),
        FreeGroup.of (Sum.inr g₁ : (G × G) ⊕ G)⁆ * (FreeGroup.of (Sum.inl (g ^ q, g₁ ^ q)))⁻¹) ∨
      (∃ g h : G,
        x = FreeGroup.of (Sum.inr ⁅g, h⁆) * (FreeGroup.of (Sum.inl (g, h)) ^ q)⁻¹) ∨
      (q = 0 ∧ ∃ g : G, x = FreeGroup.of (Sum.inr g)) := by
  simp only [nonabelianTensorModRelSet, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

/-- Normal closure of `nonabelianTensorModRelSet q G` in
$\mathrm{FreeGroup}((G \times G) \oplus G)$. -/
def nonabelianTensorModRelSubgroup (q : ℕ) (G : Type*) [Group G] :
    Subgroup (FreeGroup ((G × G) ⊕ G)) :=
  Subgroup.normalClosure (nonabelianTensorModRelSet q G)

/-- Definitional unfolding equality for `nonabelianTensorModRelSubgroup`. -/
lemma nonabelianTensorModRelSubgroup_def (q : ℕ) (G : Type*) [Group G] :
    nonabelianTensorModRelSubgroup q G = Subgroup.normalClosure (nonabelianTensorModRelSet q G) :=
  rfl

/-- Normality of `nonabelianTensorModRelSubgroup q G`. -/
instance instNormalRelSubgroup (q : ℕ) (G : Type*) [Group G] :
    (nonabelianTensorModRelSubgroup q G).Normal :=
  Subgroup.normalClosure_normal

/-- The **non-abelian tensor square modulo $q$** ($G \otimes^q G$) of a group $G$. -/
def NonabelianTensorSquareMod (q : ℕ) (G : Type*) [Group G] : Type _ :=
  FreeGroup ((G × G) ⊕ G) ⧸ nonabelianTensorModRelSubgroup q G
deriving Group, Inhabited

/-- Canonical quotient homomorphism from $\mathrm{FreeGroup}((G \times G) \oplus G)$ onto
$G \otimes^q G$. -/
def mkTensorModHom (q : ℕ) (G : Type*) [Group G] :
    FreeGroup ((G × G) ⊕ G) →* NonabelianTensorSquareMod q G :=
  QuotientGroup.mk' (nonabelianTensorModRelSubgroup q G)

/-- Definitional equality for `mkTensorModHom`. -/
lemma mkTensorModHom_def (q : ℕ) (G : Type*) [Group G] :
    mkTensorModHom q G = QuotientGroup.mk' (nonabelianTensorModRelSubgroup q G) := rfl

end Presentation

section TensorModUniversal

variable {q : ℕ} {G H K Q : Type*} [Group G] [Group H] [Group K] [Group Q]

/-- Pure tensor generator $g \otimes^q h$ in `NonabelianTensorSquareMod q G`. -/
def tensorMod (q : ℕ) (g h : G) : NonabelianTensorSquareMod q G :=
  QuotientGroup.mk (s := nonabelianTensorModRelSubgroup q G) (FreeGroup.of (Sum.inl (g, h)))

/-- Definitional equality for `tensorMod`. -/
lemma tensorMod_def (q : ℕ) (g h : G) :
    tensorMod q g h =
      QuotientGroup.mk (s := nonabelianTensorModRelSubgroup q G) (FreeGroup.of (Sum.inl (g, h))) :=
  rfl

/-- Power-diagonal generator $\{g\}$ in `NonabelianTensorSquareMod q G`. -/
def diagMod (q : ℕ) (g : G) : NonabelianTensorSquareMod q G :=
  QuotientGroup.mk (s := nonabelianTensorModRelSubgroup q G) (FreeGroup.of (Sum.inr g))

/-- Definitional equality for `diagMod`. -/
lemma diagMod_def (q : ℕ) (g : G) :
    diagMod q g =
      QuotientGroup.mk (s := nonabelianTensorModRelSubgroup q G) (FreeGroup.of (Sum.inr g)) := rfl

@[simp, grind =]
theorem mkTensorModHom_of_inl (g h : G) :
    mkTensorModHom q G (FreeGroup.of (Sum.inl (g, h))) = tensorMod q g h := rfl

@[simp, grind =]
theorem mkTensorModHom_of_inr (g : G) :
    mkTensorModHom q G (FreeGroup.of (Sum.inr g)) = diagMod q g := rfl

private lemma mkTensorModHom_eq_one_of_mem_relSet (x : FreeGroup ((G × G) ⊕ G))
    (hx : x ∈ nonabelianTensorModRelSet q G) : mkTensorModHom q G x = 1 :=
  (QuotientGroup.eq_one_iff x).mpr (Subgroup.subset_normalClosure hx)

private lemma mkTensorModHom_list_prod (L : List (FreeGroup ((G × G) ⊕ G))) :
    mkTensorModHom q G L.prod = (L.map (mkTensorModHom q G)).prod :=
  map_list_prod (mkTensorModHom q G) L

/-- Left crossed-derivation identity in $G \otimes^q G$. -/
theorem tensorMod_mul_left (g g₁ h : G) :
    tensorMod q (g * g₁) h = tensorMod q (g * g₁ * g⁻¹) (g * h * g⁻¹) * tensorMod q g h := by
  apply mul_inv_eq_one.mp
  have hx := mkTensorModHom_eq_one_of_mem_relSet (q := q) (G := G) _
    (mem_nonabelianTensorModRelSet_iff.mpr (Or.inl ⟨g, g₁, h, rfl⟩))
  simpa only [map_mul, map_inv, mkTensorModHom_of_inl] using hx

/-- Right crossed-derivation identity in $G \otimes^q G$. -/
theorem tensorMod_mul_right (g h h₁ : G) :
    tensorMod q g (h * h₁) = tensorMod q g h * tensorMod q (h * g * h⁻¹) (h * h₁ * h⁻¹) := by
  apply mul_inv_eq_one.mp
  have hx := mkTensorModHom_eq_one_of_mem_relSet (q := q) (G := G) _
    (mem_nonabelianTensorModRelSet_iff.mpr (Or.inr (Or.inl ⟨g, h, h₁, rfl⟩)))
  simpa only [map_mul, map_inv, mkTensorModHom_of_inl] using hx

/-- Conjugation of a pure tensor by `diagMod q g` conjugates both slots by $g^q$. -/
theorem diagMod_conj_tensorMod (g g₁ h₁ : G) :
    diagMod q g * tensorMod q g₁ h₁ * (diagMod q g)⁻¹ =
      tensorMod q (g ^ q * g₁ * (g ^ q)⁻¹) (g ^ q * h₁ * (g ^ q)⁻¹) := by
  apply mul_inv_eq_one.mp
  have hx := mkTensorModHom_eq_one_of_mem_relSet (q := q) (G := G) _
    (mem_nonabelianTensorModRelSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨g, g₁, h₁, rfl⟩))))
  simpa only [map_mul, map_inv, mkTensorModHom_of_inl, mkTensorModHom_of_inr] using hx

/-- Multiplicative expansion of `diagMod q (g * g₁)`. -/
theorem diagMod_mul (g g₁ : G) :
    diagMod q (g * g₁) = diagMod q g * ((List.range (q - 1)).map fun j : ℕ ↦
      tensorMod q g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
        (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod * diagMod q g₁ := by
  apply mul_inv_eq_one.mp
  have hx := mkTensorModHom_eq_one_of_mem_relSet (q := q) (G := G) _
    (mem_nonabelianTensorModRelSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, g₁, rfl⟩)))))
  simpa only [map_mul, map_inv, mkTensorModHom_list_prod, List.map_map, Function.comp_def,
    mkTensorModHom_of_inl, mkTensorModHom_of_inr] using hx

/-- Commutator of two power-diagonal generators: $[\{g\}, \{g_1\}] = g^q \otimes^q g_1^q$. -/
theorem commutatorElement_diagMod (g g₁ : G) :
    ⁅diagMod q g, diagMod q g₁⁆ = tensorMod q (g ^ q) (g₁ ^ q) := by
  apply mul_inv_eq_one.mp
  have hx := mkTensorModHom_eq_one_of_mem_relSet (q := q) (G := G) _
    (mem_nonabelianTensorModRelSet_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, g₁, rfl⟩))))))
  simpa only [map_mul, map_inv, map_commutatorElement, mkTensorModHom_of_inl,
    mkTensorModHom_of_inr] using hx

/-- Value of `diagMod q` on a group commutator: $\{[g, h]\} = (g \otimes^q h)^q$. -/
theorem diagMod_commutator (g h : G) : diagMod q ⁅g, h⁆ = (tensorMod q g h) ^ q := by
  apply mul_inv_eq_one.mp
  have hx := mkTensorModHom_eq_one_of_mem_relSet (q := q) (G := G) _
    (mem_nonabelianTensorModRelSet_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, h, rfl⟩)))))))
  simpa only [map_mul, map_inv, map_pow, mkTensorModHom_of_inl, mkTensorModHom_of_inr] using hx

/-- At $q = 0$, every power-diagonal generator `diagMod 0 g` equals $1$. -/
@[simp]
theorem diagMod_zero_eq_one (g : G) : diagMod 0 g = 1 :=
  mkTensorModHom_eq_one_of_mem_relSet (q := 0) (G := G) _
    (mem_nonabelianTensorModRelSet_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, g, rfl⟩)))))))

/-- Predicate characterizing pairs `(f : G → G → Q, d : G → Q)` satisfying the defining
relations of `NonabelianTensorSquareMod q G`. -/
def IsTensorModHom (q : ℕ) (f : G → G → Q) (d : G → Q) : Prop :=
  (∀ g g₁ h : G, f (g * g₁) h = f (g * g₁ * g⁻¹) (g * h * g⁻¹) * f g h) ∧
  (∀ g h h₁ : G, f g (h * h₁) = f g h * f (h * g * h⁻¹) (h * h₁ * h⁻¹)) ∧
  (∀ g g₁ h₁ : G, d g * f g₁ h₁ * (d g)⁻¹ =
    f (g ^ q * g₁ * (g ^ q)⁻¹) (g ^ q * h₁ * (g ^ q)⁻¹)) ∧
  (∀ g g₁ : G, d (g * g₁) = d g * ((List.range (q - 1)).map fun j : ℕ ↦
    f g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
      (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod * d g₁) ∧
  (∀ g g₁ : G, ⁅d g, d g₁⁆ = f (g ^ q) (g₁ ^ q)) ∧
  (∀ g h : G, d ⁅g, h⁆ = (f g h) ^ q) ∧
  (q = 0 → ∀ g : G, d g = 1)

/-- Definitional unfolding equality for `IsTensorModHom`. -/
lemma isTensorModHom_def (q : ℕ) (f : G → G → Q) (d : G → Q) :
    IsTensorModHom q f d =
      ((∀ g g₁ h : G, f (g * g₁) h = f (g * g₁ * g⁻¹) (g * h * g⁻¹) * f g h) ∧
      (∀ g h h₁ : G, f g (h * h₁) = f g h * f (h * g * h⁻¹) (h * h₁ * h⁻¹)) ∧
      (∀ g g₁ h₁ : G, d g * f g₁ h₁ * (d g)⁻¹ =
        f (g ^ q * g₁ * (g ^ q)⁻¹) (g ^ q * h₁ * (g ^ q)⁻¹)) ∧
      (∀ g g₁ : G, d (g * g₁) = d g * ((List.range (q - 1)).map fun j : ℕ ↦
        f g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
          (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod * d g₁) ∧
      (∀ g g₁ : G, ⁅d g, d g₁⁆ = f (g ^ q) (g₁ ^ q)) ∧
      (∀ g h : G, d ⁅g, h⁆ = (f g h) ^ q) ∧
      (q = 0 → ∀ g : G, d g = 1)) := rfl

/-- Logical equivalence characterizing `IsTensorModHom q f d`. -/
@[simp, grind =]
theorem isTensorModHom_iff {q : ℕ} {f : G → G → Q} {d : G → Q} :
    IsTensorModHom q f d ↔
      (∀ g g₁ h : G, f (g * g₁) h = f (g * g₁ * g⁻¹) (g * h * g⁻¹) * f g h) ∧
      (∀ g h h₁ : G, f g (h * h₁) = f g h * f (h * g * h⁻¹) (h * h₁ * h⁻¹)) ∧
      (∀ g g₁ h₁ : G, d g * f g₁ h₁ * (d g)⁻¹ =
        f (g ^ q * g₁ * (g ^ q)⁻¹) (g ^ q * h₁ * (g ^ q)⁻¹)) ∧
      (∀ g g₁ : G, d (g * g₁) = d g * ((List.range (q - 1)).map fun j : ℕ ↦
        f g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
          (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod * d g₁) ∧
      (∀ g g₁ : G, ⁅d g, d g₁⁆ = f (g ^ q) (g₁ ^ q)) ∧
      (∀ g h : G, d ⁅g, h⁆ = (f g h) ^ q) ∧
      (q = 0 → ∀ g : G, d g = 1) := Iff.rfl

/-- Left crossed-derivation law of an `IsTensorModHom` pair. -/
theorem IsTensorModHom.map_mul_left {f : G → G → Q} {d : G → Q} (hf : IsTensorModHom q f d)
    (g g₁ h : G) : f (g * g₁) h = f (g * g₁ * g⁻¹) (g * h * g⁻¹) * f g h := hf.1 g g₁ h

/-- Right crossed-derivation law of an `IsTensorModHom` pair. -/
theorem IsTensorModHom.map_mul_right {f : G → G → Q} {d : G → Q} (hf : IsTensorModHom q f d)
    (g h h₁ : G) : f g (h * h₁) = f g h * f (h * g * h⁻¹) (h * h₁ * h⁻¹) := hf.2.1 g h h₁

/-- Power-diagonal conjugation law of an `IsTensorModHom` pair. -/
theorem IsTensorModHom.diag_conj_map {f : G → G → Q} {d : G → Q} (hf : IsTensorModHom q f d)
    (g g₁ h₁ : G) :
    d g * f g₁ h₁ * (d g)⁻¹ = f (g ^ q * g₁ * (g ^ q)⁻¹) (g ^ q * h₁ * (g ^ q)⁻¹) :=
  hf.2.2.1 g g₁ h₁

/-- Multiplicative expansion law for the power-diagonal component of `IsTensorModHom`. -/
theorem IsTensorModHom.diag_mul {f : G → G → Q} {d : G → Q} (hf : IsTensorModHom q f d)
    (g g₁ : G) :
    d (g * g₁) = d g * ((List.range (q - 1)).map fun j : ℕ ↦
      f g⁻¹ ((g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
        (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod * d g₁ :=
  hf.2.2.2.1 g g₁

/-- Commutator identity for the power-diagonal component of `IsTensorModHom`. -/
theorem IsTensorModHom.commutatorElement_diag {f : G → G → Q} {d : G → Q}
    (hf : IsTensorModHom q f d) (g g₁ : G) : ⁅d g, d g₁⁆ = f (g ^ q) (g₁ ^ q) :=
  hf.2.2.2.2.1 g g₁

/-- Value on commutators for the power-diagonal component of `IsTensorModHom`. -/
theorem IsTensorModHom.diag_commutator {f : G → G → Q} {d : G → Q} (hf : IsTensorModHom q f d)
    (g h : G) : d ⁅g, h⁆ = (f g h) ^ q := hf.2.2.2.2.2.1 g h

/-- Vanishing at $q = 0$ of the power-diagonal component of `IsTensorModHom`. -/
theorem IsTensorModHom.diag_zero_eq_one {f : G → G → Q} {d : G → Q} (hf : IsTensorModHom 0 f d)
    (g : G) : d g = 1 := hf.2.2.2.2.2.2 rfl g

end TensorModUniversal

/-- The universal generators `(tensorMod q, diagMod q)` form an `IsTensorModHom` pair. -/
theorem isTensorModHom_tensorMod (q : ℕ) (G : Type*) [Group G] :
    IsTensorModHom q (tensorMod (G := G) q) (diagMod q) :=
  ⟨tensorMod_mul_left, tensorMod_mul_right, diagMod_conj_tensorMod, diagMod_mul,
    commutatorElement_diagMod, diagMod_commutator, fun hq g ↦ hq ▸ diagMod_zero_eq_one g⟩

section TensorModUniversal

variable {q : ℕ} {G H K Q : Type*} [Group G] [Group H] [Group K] [Group Q]

/-- Precomposing an `IsTensorModHom` pair with `φ : G →* H` preserves `IsTensorModHom`. -/
theorem IsTensorModHom.comp_monoidHom {f : H → H → Q} {d : H → Q} (hf : IsTensorModHom q f d)
    (φ : G →* H) : IsTensorModHom q (fun g h ↦ f (φ g) (φ h)) (fun g ↦ d (φ g)) := by
  refine ⟨fun g g₁ h ↦ ?_, fun g h h₁ ↦ ?_, fun g g₁ h₁ ↦ ?_, fun g g₁ ↦ ?_,
    fun g g₁ ↦ ?_, fun g h ↦ ?_, fun hq g ↦ hf.2.2.2.2.2.2 hq (φ g)⟩ <;> dsimp only
  · rw [map_mul, hf.map_mul_left]; simp only [map_mul, map_inv]
  · rw [map_mul, hf.map_mul_right]; simp only [map_mul, map_inv]
  · rw [hf.diag_conj_map]; simp only [map_mul, map_inv, map_pow]
  · rw [map_mul, hf.diag_mul]
    congr 2; refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
    simp only [map_mul, map_inv, map_pow, map_zpow]
  · rw [map_pow, map_pow, hf.commutatorElement_diag]
  · rw [map_commutatorElement, hf.diag_commutator]

/-- Every `IsTensorModHom` pair annihilates `nonabelianTensorModRelSubgroup q G`. -/
theorem tensorModRelSubgroup_le_ker_lift {f : G → G → Q} {d : G → Q} (hf : IsTensorModHom q f d) :
    nonabelianTensorModRelSubgroup q G ≤
      (FreeGroup.lift (Sum.elim (fun p : G × G ↦ f p.1 p.2) d)).ker := by
  apply Subgroup.normalClosure_le_normal
  intro x hx
  rw [mem_nonabelianTensorModRelSet_iff] at hx
  rcases hx with ⟨g, g₁, h, rfl⟩ | ⟨g, h, h₁, rfl⟩ | ⟨g, g₁, h₁, rfl⟩ | ⟨g, g₁, rfl⟩ |
    ⟨g, g₁, rfl⟩ | ⟨g, h, rfl⟩ | ⟨rfl, g, rfl⟩
  · change FreeGroup.lift (Sum.elim (fun p : G × G ↦ f p.1 p.2) d) _ = 1
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl]
    exact mul_inv_eq_one.mpr (hf.map_mul_left g g₁ h)
  · change FreeGroup.lift (Sum.elim (fun p : G × G ↦ f p.1 p.2) d) _ = 1
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl]
    exact mul_inv_eq_one.mpr (hf.map_mul_right g h h₁)
  · change FreeGroup.lift (Sum.elim (fun p : G × G ↦ f p.1 p.2) d) _ = 1
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
    exact mul_inv_eq_one.mpr (hf.diag_conj_map g g₁ h₁)
  · change FreeGroup.lift (Sum.elim (fun p : G × G ↦ f p.1 p.2) d) _ = 1
    simp only [map_mul, map_inv, map_list_prod, List.map_map, Function.comp_def,
      FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
    exact mul_inv_eq_one.mpr (hf.diag_mul g g₁)
  · change FreeGroup.lift (Sum.elim (fun p : G × G ↦ f p.1 p.2) d) _ = 1
    simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of,
      Sum.elim_inl, Sum.elim_inr]
    exact mul_inv_eq_one.mpr (hf.commutatorElement_diag g g₁)
  · change FreeGroup.lift (Sum.elim (fun p : G × G ↦ f p.1 p.2) d) _ = 1
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
    exact mul_inv_eq_one.mpr (hf.diag_commutator g h)
  · change FreeGroup.lift (Sum.elim (fun p : G × G ↦ f p.1 p.2) d) _ = 1
    simp only [FreeGroup.lift_apply_of, Sum.elim_inr]
    exact hf.diag_zero_eq_one g

/-- Universal lift from `NonabelianTensorSquareMod q G` to `Q`. -/
def liftTensorMod (q : ℕ) (f : G → G → Q) (d : G → Q) (hf : IsTensorModHom q f d) :
    NonabelianTensorSquareMod q G →* Q :=
  QuotientGroup.lift (nonabelianTensorModRelSubgroup q G)
    (FreeGroup.lift (Sum.elim (fun p : G × G ↦ f p.1 p.2) d))
    (tensorModRelSubgroup_le_ker_lift hf)

/-- Definitional unfolding equality for `liftTensorMod`. -/
lemma liftTensorMod_def (q : ℕ) (f : G → G → Q) (d : G → Q) (hf : IsTensorModHom q f d) :
    liftTensorMod q f d hf =
      QuotientGroup.lift (nonabelianTensorModRelSubgroup q G)
        (FreeGroup.lift (Sum.elim (fun p : G × G ↦ f p.1 p.2) d))
        (tensorModRelSubgroup_le_ker_lift hf) := rfl

@[simp, grind =]
theorem liftTensorMod_tensorMod (f : G → G → Q) (d : G → Q) (hf : IsTensorModHom q f d)
    (g h : G) : liftTensorMod q f d hf (tensorMod q g h) = f g h := by
  change QuotientGroup.lift (nonabelianTensorModRelSubgroup q G) _ _
    (QuotientGroup.mk (FreeGroup.of (Sum.inl (g, h)))) = f g h
  rw [QuotientGroup.lift_mk, FreeGroup.lift_apply_of, Sum.elim_inl]

@[simp, grind =]
theorem liftTensorMod_diagMod (f : G → G → Q) (d : G → Q) (hf : IsTensorModHom q f d)
    (g : G) : liftTensorMod q f d hf (diagMod q g) = d g := by
  change QuotientGroup.lift (nonabelianTensorModRelSubgroup q G) _ _
    (QuotientGroup.mk (FreeGroup.of (Sum.inr g))) = d g
  rw [QuotientGroup.lift_mk, FreeGroup.lift_apply_of, Sum.elim_inr]

/-- Two homomorphisms out of `NonabelianTensorSquareMod q G` agree iff they agree on
`tensorMod q g h` and `diagMod q g`. -/
@[ext]
theorem tensorMod_hom_ext {Φ Ψ : NonabelianTensorSquareMod q G →* Q}
    (ht : ∀ g h : G, Φ (tensorMod q g h) = Ψ (tensorMod q g h))
    (hd : ∀ g : G, Φ (diagMod q g) = Ψ (diagMod q g)) : Φ = Ψ := by
  ext x
  refine QuotientGroup.induction_on x fun z ↦ DFunLike.congr_fun
    (FreeGroup.ext_hom (Φ.comp (mkTensorModHom q G)) (Ψ.comp (mkTensorModHom q G)) fun s ↦ by
      rcases s with ⟨g, h⟩ | g; exacts [ht g h, hd g]) z

/-- Equivalence of homomorphisms out of `NonabelianTensorSquareMod q G`. -/
theorem tensorMod_hom_eq_iff {Φ Ψ : NonabelianTensorSquareMod q G →* Q} :
    Φ = Ψ ↔ (∀ g h : G, Φ (tensorMod q g h) = Ψ (tensorMod q g h)) ∧
      (∀ g : G, Φ (diagMod q g) = Ψ (diagMod q g)) :=
  ⟨fun h ↦ ⟨fun _ _ ↦ by rw [h], fun _ ↦ by rw [h]⟩, fun ⟨ht, hd⟩ ↦ tensorMod_hom_ext ht hd⟩

/-- Uniqueness of `liftTensorMod`. -/
theorem liftTensorMod_unique {f : G → G → Q} {d : G → Q} (hf : IsTensorModHom q f d)
    {Φ : NonabelianTensorSquareMod q G →* Q}
    (ht : ∀ g h : G, Φ (tensorMod q g h) = f g h)
    (hd : ∀ g : G, Φ (diagMod q g) = d g) : Φ = liftTensorMod q f d hf :=
  tensorMod_hom_ext (fun g h ↦ by rw [ht, liftTensorMod_tensorMod])
    (fun g ↦ by rw [hd, liftTensorMod_diagMod])

/-- Any subgroup of `NonabelianTensorSquareMod q G` containing all generators equals `⊤`. -/
theorem tensorSquareMod_subgroup_eq_top {S : Subgroup (NonabelianTensorSquareMod q G)}
    (ht : ∀ g h : G, tensorMod q g h ∈ S) (hd : ∀ g : G, diagMod q g ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  refine QuotientGroup.induction_on x fun z ↦ ?_
  change mkTensorModHom q G z ∈ S
  refine FreeGroup.induction_on z (by rw [map_one]; exact S.one_mem) ?_
    (fun s ih ↦ by rw [map_inv]; exact S.inv_mem ih)
    (fun _ _ ih₁ ih₂ ↦ by rw [map_mul]; exact S.mul_mem ih₁ ih₂)
  rintro (⟨g, h⟩ | g); exacts [ht g h, hd g]

/-- Functorial homomorphism $(G \otimes^q G) \to_* (H \otimes^q H)$ induced by
$\varphi : G \to_* H$. -/
def mapTensorMod (q : ℕ) (φ : G →* H) :
    NonabelianTensorSquareMod q G →* NonabelianTensorSquareMod q H :=
  liftTensorMod q (fun g h ↦ tensorMod q (φ g) (φ h)) (fun g ↦ diagMod q (φ g))
    ((isTensorModHom_tensorMod q H).comp_monoidHom φ)

/-- Definitional unfolding equality for `mapTensorMod`. -/
lemma mapTensorMod_def (q : ℕ) (φ : G →* H) :
    mapTensorMod q φ =
      liftTensorMod q (fun g h ↦ tensorMod q (φ g) (φ h)) (fun g ↦ diagMod q (φ g))
        ((isTensorModHom_tensorMod q H).comp_monoidHom φ) := rfl

@[simp, grind =]
theorem mapTensorMod_tensorMod (φ : G →* H) (g h : G) :
    mapTensorMod q φ (tensorMod q g h) = tensorMod q (φ g) (φ h) :=
  liftTensorMod_tensorMod _ _ _ g h

@[simp, grind =]
theorem mapTensorMod_diagMod (φ : G →* H) (g : G) :
    mapTensorMod q φ (diagMod q g) = diagMod q (φ g) :=
  liftTensorMod_diagMod _ _ _ g

@[simp]
theorem mapTensorMod_id :
    mapTensorMod q (MonoidHom.id G) = MonoidHom.id (NonabelianTensorSquareMod q G) := by
  ext <;> simp

/-- Composition functoriality for `mapTensorMod`. -/
theorem mapTensorMod_comp (ψ : H →* K) (φ : G →* H) :
    mapTensorMod q (ψ.comp φ) = (mapTensorMod q ψ).comp (mapTensorMod q φ) := by
  ext <;> simp

@[simp]
theorem mapTensorMod_comp_apply (ψ : H →* K) (φ : G →* H) (x : NonabelianTensorSquareMod q G) :
    mapTensorMod q ψ (mapTensorMod q φ x) = mapTensorMod q (ψ.comp φ) x :=
  (DFunLike.congr_fun (mapTensorMod_comp ψ φ) x).symm

/-- Surjectivity preservation for `mapTensorMod`. -/
theorem mapTensorMod_surjective {φ : G →* H} (hφ : Function.Surjective φ) :
    Function.Surjective (mapTensorMod q φ) := by
  rw [← MonoidHom.range_eq_top]
  refine tensorSquareMod_subgroup_eq_top (fun h₁ h₂ ↦ ?_) (fun h ↦ ?_)
  · obtain ⟨g₁, rfl⟩ := hφ h₁; obtain ⟨g₂, rfl⟩ := hφ h₂
    exact ⟨tensorMod q g₁ g₂, mapTensorMod_tensorMod φ g₁ g₂⟩
  · obtain ⟨g, rfl⟩ := hφ h; exact ⟨diagMod q g, mapTensorMod_diagMod φ g⟩

/-- Group isomorphism $(G \otimes^q G) \simeq_* (H \otimes^q H)$ induced by $e : G \simeq_* H$. -/
def mapEquivTensorMod (q : ℕ) (e : G ≃* H) :
    NonabelianTensorSquareMod q G ≃* NonabelianTensorSquareMod q H :=
  { mapTensorMod q e.toMonoidHom with
    invFun := mapTensorMod q e.symm.toMonoidHom
    left_inv := fun x ↦ by simp
    right_inv := fun y ↦ by simp }

@[simp, grind =]
theorem mapEquivTensorMod_apply (e : G ≃* H) (x : NonabelianTensorSquareMod q G) :
    mapEquivTensorMod q e x = mapTensorMod q e.toMonoidHom x := rfl

@[simp]
theorem mapEquivTensorMod_symm (e : G ≃* H) :
    (mapEquivTensorMod q e).symm = mapEquivTensorMod q e.symm := rfl

/-- Evaluation of `(mapEquivTensorMod q e).symm` via `mapTensorMod`. -/
theorem mapEquivTensorMod_symm_apply (e : G ≃* H) (y : NonabelianTensorSquareMod q H) :
    (mapEquivTensorMod q e).symm y = mapTensorMod q e.symm.toMonoidHom y := rfl

@[simp]
theorem mapEquivTensorMod_refl :
    mapEquivTensorMod q (MulEquiv.refl G) = MulEquiv.refl (NonabelianTensorSquareMod q G) := by
  ext x; change mapTensorMod q (MonoidHom.id G) x = x; simp

/-- Transitivity of `mapEquivTensorMod`. -/
theorem mapEquivTensorMod_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    mapEquivTensorMod q (e₁.trans e₂) =
      (mapEquivTensorMod q e₁).trans (mapEquivTensorMod q e₂) := by
  ext x; simp

/-- Left conjugation action of $G$ on `NonabelianTensorSquareMod q G` via automorphisms. -/
def conjAutTensorMod (q : ℕ) : G →* MulAut (NonabelianTensorSquareMod q G) where
  toFun x := mapEquivTensorMod q (MulAut.conj x)
  map_one' := by rw [map_one, MulAut.one_def, mapEquivTensorMod_refl, ← MulAut.one_def]
  map_mul' x y := by rw [map_mul, MulAut.mul_def, MulAut.mul_def, mapEquivTensorMod_trans]

/-- Unfolding equality for `conjAutTensorMod x`. -/
theorem conjAutTensorMod_apply (x : G) :
    conjAutTensorMod q x = mapEquivTensorMod q (MulAut.conj x) := rfl

@[simp, grind =]
theorem conjAutTensorMod_apply_tensorMod (x g h : G) :
    conjAutTensorMod q x (tensorMod q g h) = tensorMod q (x * g * x⁻¹) (x * h * x⁻¹) := rfl

@[simp, grind =]
theorem conjAutTensorMod_apply_diagMod (x g : G) :
    conjAutTensorMod q x (diagMod q g) = diagMod q (x * g * x⁻¹) := rfl

/-- Canonical `MulDistribMulAction` of $G$ on `NonabelianTensorSquareMod q G` by conjugation. -/
instance instMulDistribMulActionTensorSquareMod :
    MulDistribMulAction G (NonabelianTensorSquareMod q G) where
  smul x t := conjAutTensorMod q x t
  one_smul t := by change conjAutTensorMod q (1 : G) t = t; rw [map_one, MulAut.one_apply]
  mul_smul x y t := by
    change conjAutTensorMod q (x * y) t = conjAutTensorMod q x (conjAutTensorMod q y t)
    rw [map_mul, MulAut.mul_apply]
  smul_one x := map_one (conjAutTensorMod q x)
  smul_mul x t₁ t₂ := map_mul (conjAutTensorMod q x) t₁ t₂

/-- Definitional formula for the $G$-action on `NonabelianTensorSquareMod q G`. -/
theorem smul_tensorSquareMod_def (x : G) (t : NonabelianTensorSquareMod q G) :
    x • t = conjAutTensorMod q x t := rfl

@[simp, grind =]
theorem smul_tensorMod (x g h : G) :
    x • tensorMod q g h = tensorMod q (x * g * x⁻¹) (x * h * x⁻¹) := rfl

@[simp, grind =]
theorem smul_diagMod (x g : G) : x • diagMod q g = diagMod q (x * g * x⁻¹) := rfl

private lemma etaPre_telescoping (g g₁ : G) {q : ℕ} (hq : 1 ≤ q) :
    ∀ k ≤ q - 1,
      g ^ q * ((List.range k).map fun j : ℕ ↦
        ⁅g⁻¹, (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
          (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1)⁆).prod =
        (g * g₁) ^ k * g * g₁ ^ (-(k : ℤ)) * g ^ ((q - 1 - k : ℕ) : ℤ)
  | 0, _ => by
    simp only [List.range_zero, List.map_nil, List.prod_nil, mul_one, pow_zero, one_mul,
      Nat.cast_zero, neg_zero, zpow_zero, Nat.sub_zero]
    rw [← zpow_one_add g ((q - 1 : ℕ) : ℤ), ← Nat.cast_one, ← Nat.cast_add,
      Nat.add_sub_of_le hq, zpow_natCast]
  | k + 1, hk => by
    have ih := etaPre_telescoping g g₁ hq k (Nat.le_of_succ_le hk)
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ← mul_assoc, ih]
    set e : ℤ := (1 : ℤ) - (q : ℤ) + ((k : ℤ) + 1)
    have hq_sub : ((q - 1 - k : ℕ) : ℤ) + (-1 : ℤ) + e = 0 := by omega
    have hq_neg : -e = ((q - 1 - (k + 1) : ℕ) : ℤ) := by omega
    have hleft : g ^ ((q - 1 - k : ℕ) : ℤ) * g⁻¹ * g ^ e = 1 := by
      rw [← zpow_neg_one g, ← zpow_add, ← zpow_add, hq_sub, zpow_zero]
    have hmid : (g ^ e)⁻¹ * g * g ^ e = g := by
      rw [← zpow_neg, ← zpow_add_one, ← zpow_add, show -e + 1 + e = 1 by omega, zpow_one]
    have hg1 : g₁ ^ (-(k : ℤ)) * g₁ ^ (k + 1) = g₁ := by
      rw [← zpow_natCast g₁ (k + 1), ← zpow_add]
      have hexp : -(k : ℤ) + ((k + 1 : ℕ) : ℤ) = 1 := by omega
      rw [hexp, zpow_one]
    rw [conj_pow, commutatorElement_def, mul_inv_rev, mul_inv_rev, inv_inv]
    calc
      _ = (g * g₁) ^ k * g * g₁ ^ (-(k : ℤ)) * (g ^ ((q - 1 - k : ℕ) : ℤ) * g⁻¹ * g ^ e) *
            g₁ ^ (k + 1) * ((g ^ e)⁻¹ * g * g ^ e) * (g₁ ^ (k + 1))⁻¹ * (g ^ e)⁻¹ := by group
      _ = (g * g₁) ^ k * g * (g₁ ^ (-(k : ℤ)) * g₁ ^ (k + 1)) * g *
            g₁ ^ (-((k + 1 : ℕ) : ℤ)) * g ^ (-e) := by
          rw [hleft, mul_one, hmid, ← zpow_natCast g₁ (k + 1), zpow_neg, zpow_neg]; group
      _ = (g * g₁) ^ (k + 1) * g * g₁ ^ (-((k + 1 : ℕ) : ℤ)) *
            g ^ ((q - 1 - (k + 1) : ℕ) : ℤ) := by
          rw [hg1, hq_neg, pow_succ]; simp only [Nat.cast_add, Nat.cast_one]; group

private lemma etaPre_diagMod_mul (q : ℕ) (g g₁ : G) :
    (g * g₁) ^ q = g ^ q * ((List.range (q - 1)).map fun j : ℕ ↦
      ⁅g⁻¹, (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * g₁ *
        (g ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1)⁆).prod * g₁ ^ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have h := etaPre_telescoping g g₁ hq (q - 1) le_rfl
    rw [Nat.sub_self, Nat.cast_zero, zpow_zero, mul_one] at h
    have hg1 : g₁ ^ (-((q - 1 : ℕ) : ℤ)) * g₁ ^ q = g₁ := by
      rw [← zpow_natCast g₁ q, ← zpow_add]
      have hexp : -((q - 1 : ℕ) : ℤ) + (q : ℤ) = 1 := by omega
      rw [hexp, zpow_one]
    calc (g * g₁) ^ q = (g * g₁) ^ (q - 1 + 1) := by congr 1; omega
      _ = (g * g₁) ^ (q - 1) * g * g₁ := by rw [pow_succ, mul_assoc]
      _ = (g * g₁) ^ (q - 1) * g * (g₁ ^ (-((q - 1 : ℕ) : ℤ)) * g₁ ^ q) := by rw [hg1]
      _ = (g * g₁) ^ (q - 1) * g * g₁ ^ (-((q - 1 : ℕ) : ℤ)) * g₁ ^ q := by group
      _ = _ := by rw [h]

end TensorModUniversal

/-- The pairs `((g, h) ↦ ⁅g, h⁆, g ↦ g ^ q)` satisfy `IsTensorModHom q`. -/
theorem isTensorModHom_commutator_pow (q : ℕ) (G : Type*) [Group G] :
    IsTensorModHom q (fun g h : G ↦ ⁅g, h⁆) (fun g : G ↦ g ^ q) := by
  refine ⟨fun g g₁ h ↦ ?_, fun g h h₁ ↦ ?_, fun g g₁ h₁ ↦ ?_,
    etaPre_diagMod_mul q, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun hq g ↦ by simp [hq]⟩
  · simp only [commutatorElement_def]; group
  · simp only [commutatorElement_def]; group
  · simp only [commutatorElement_def]; group

/-- Canonical boundary homomorphism $\eta_{\mathrm{pre}} : G \otimes^q G \to_* G$. -/
def etaPre (q : ℕ) (G : Type*) [Group G] : NonabelianTensorSquareMod q G →* G :=
  liftTensorMod q (fun g h : G ↦ ⁅g, h⁆) (fun g : G ↦ g ^ q) (isTensorModHom_commutator_pow q G)

/-- Definitional unfolding equality for `etaPre`. -/
lemma etaPre_def (q : ℕ) (G : Type*) [Group G] :
    etaPre q G = liftTensorMod q (fun g h : G ↦ ⁅g, h⁆) (fun g : G ↦ g ^ q)
      (isTensorModHom_commutator_pow q G) := rfl

section TensorModUniversal

variable {q : ℕ} {G H : Type*} [Group G] [Group H]

@[simp, grind =]
theorem etaPre_tensorMod (g h : G) : etaPre q G (tensorMod q g h) = ⁅g, h⁆ :=
  liftTensorMod_tensorMod _ _ _ g h

@[simp, grind =]
theorem etaPre_diagMod (g : G) : etaPre q G (diagMod q g) = g ^ q :=
  liftTensorMod_diagMod _ _ _ g

/-- Naturality of `etaPre` under group homomorphisms. -/
theorem map_comp_etaPre (φ : G →* H) :
    φ.comp (etaPre q G) = (etaPre q H).comp (mapTensorMod q φ) := by
  ext <;> simp

end TensorModUniversal

section StructuralIdentities

/-- Normal subgroup $\nabla^q(G) \trianglelefteq G \otimes^q G$ generated by diagonal tensors. -/
def nablaMod (q : ℕ) (G : Type*) [Group G] : Subgroup (NonabelianTensorSquareMod q G) :=
  Subgroup.normalClosure {x | ∃ g : G, x = tensorMod q g g}

/-- Definitional unfolding equality for `nablaMod`. -/
lemma nablaMod_def (q : ℕ) (G : Type*) [Group G] :
    nablaMod q G = Subgroup.normalClosure {x | ∃ g : G, x = tensorMod q g g} := rfl

/-- Normality of `nablaMod q G`. -/
instance instNormalNablaMod (q : ℕ) (G : Type*) [Group G] : (nablaMod q G).Normal :=
  Subgroup.normalClosure_normal

/-- Normal subgroup $\Delta^q(G) \trianglelefteq G \otimes^q G$ generated by symmetric products. -/
def deltaMod (q : ℕ) (G : Type*) [Group G] : Subgroup (NonabelianTensorSquareMod q G) :=
  Subgroup.normalClosure {x | ∃ g h : G, x = tensorMod q g h * tensorMod q h g}

/-- Definitional unfolding equality for `deltaMod`. -/
lemma deltaMod_def (q : ℕ) (G : Type*) [Group G] :
    deltaMod q G = Subgroup.normalClosure {x | ∃ g h : G, x = tensorMod q g h * tensorMod q h g} :=
  rfl

/-- Normality of `deltaMod q G`. -/
instance instNormalDeltaMod (q : ℕ) (G : Type*) [Group G] : (deltaMod q G).Normal :=
  Subgroup.normalClosure_normal

variable {q : ℕ} {G : Type*} [Group G]

@[simp, grind =]
theorem tensorMod_one_left (h : G) : tensorMod q (1 : G) h = 1 := by
  have h1 := tensorMod_mul_left (q := q) (1 : G) 1 h
  simp only [mul_one, inv_one, one_mul] at h1; exact left_eq_mul.mp h1

@[simp, grind =]
theorem tensorMod_one_right (g : G) : tensorMod q g (1 : G) = 1 := by
  have h1 := tensorMod_mul_right (q := q) g 1 1
  simp only [mul_one, inv_one, one_mul] at h1; exact left_eq_mul.mp h1

private lemma tensorMod_mul_left_smul (g₁ g₂ h : G) :
    tensorMod q (g₁ * g₂) h = (g₁ • tensorMod q g₂ h) * tensorMod q g₁ h := by
  rw [tensorMod_mul_left, smul_tensorMod]

private lemma tensorMod_mul_right_smul (g h₁ h₂ : G) :
    tensorMod q g (h₁ * h₂) = tensorMod q g h₁ * (h₁ • tensorMod q g h₂) := by
  rw [tensorMod_mul_right, smul_tensorMod]

/-- Left inversion law in $G \otimes^q G$. -/
theorem tensorMod_inv_left (g h : G) : tensorMod q g⁻¹ h = g⁻¹ • (tensorMod q g h)⁻¹ := by
  have h1 : (1 : NonabelianTensorSquareMod q G) = (g • tensorMod q g⁻¹ h) * tensorMod q g h := by
    rw [← tensorMod_mul_left_smul, mul_inv_cancel, tensorMod_one_left]
  rw [← eq_inv_of_mul_eq_one_left h1.symm, inv_smul_smul]

/-- Right inversion law in $G \otimes^q G$. -/
theorem tensorMod_inv_right (g h : G) : tensorMod q g h⁻¹ = h⁻¹ • (tensorMod q g h)⁻¹ := by
  have h1 : (1 : NonabelianTensorSquareMod q G) = tensorMod q g h * (h • tensorMod q g h⁻¹) := by
    rw [← tensorMod_mul_right_smul, mul_inv_cancel, tensorMod_one_right]
  rw [← eq_inv_of_mul_eq_one_right h1.symm, inv_smul_smul]

private lemma smul_tensorMod_mul_tensorMod_eq (x y a b : G) :
    ((x * y) • tensorMod q a b) * tensorMod q x y =
      tensorMod q x y * ((y * x) • tensorMod q a b) := by
  refine mul_left_cancel (a := x • tensorMod q a y) (mul_right_cancel (b := y • tensorMod q x b) ?_)
  calc
    (x • tensorMod q a y) * (((x * y) • tensorMod q a b) * tensorMod q x y) *
        (y • tensorMod q x b)
      = ((x • tensorMod q a y) * (x • y • tensorMod q a b)) *
          (tensorMod q x y * (y • tensorMod q x b)) := by rw [mul_smul]; group
    _ = (x • tensorMod q a (y * b)) * tensorMod q x (y * b) := by
        rw [← smul_mul', ← tensorMod_mul_right_smul a y b, ← tensorMod_mul_right_smul x y b]
    _ = tensorMod q (x * a) y * (y • tensorMod q (x * a) b) := by
        rw [← tensorMod_mul_left_smul x a (y * b), tensorMod_mul_right_smul (x * a) y b]
    _ = ((x • tensorMod q a y) * tensorMod q x y) *
          (((y * x) • tensorMod q a b) * (y • tensorMod q x b)) := by
        rw [tensorMod_mul_left_smul x a y, tensorMod_mul_left_smul x a b, smul_mul', smul_smul]
    _ = (x • tensorMod q a y) * (tensorMod q x y * ((y * x) • tensorMod q a b)) *
          (y • tensorMod q x b) := by group

/-- Pure Peiffer identity on generators of $G \otimes^q G$. -/
theorem tensorMod_peiffer (g h g₁ h₁ : G) :
    tensorMod q g h * tensorMod q g₁ h₁ * (tensorMod q g h)⁻¹ = ⁅g, h⁆ • tensorMod q g₁ h₁ := by
  have h1 := smul_tensorMod_mul_tensorMod_eq (q := q) g h
    ((h * g)⁻¹ * g₁ * (h * g)) ((h * g)⁻¹ * h₁ * (h * g))
  have ht : tensorMod q ((h * g)⁻¹ * g₁ * (h * g)) ((h * g)⁻¹ * h₁ * (h * g)) =
      (h * g)⁻¹ • tensorMod q g₁ h₁ := by rw [smul_tensorMod, inv_inv]
  have hcomm : (g * h) * (h * g)⁻¹ = ⁅g, h⁆ := by rw [commutatorElement_def]; group
  rw [ht, smul_inv_smul, smul_smul, hcomm] at h1
  exact (eq_mul_inv_of_mul_eq h1).symm

private lemma tensorMod_peiffer_inv (g h g₁ h₁ : G) :
    ⁅g, h⁆ • (tensorMod q g₁ h₁)⁻¹ =
      tensorMod q g h * (tensorMod q g₁ h₁)⁻¹ * (tensorMod q g h)⁻¹ := by
  rw [smul_inv', ← tensorMod_peiffer]; group

private lemma tensorMod_peiffer_symm_inv (g h g₁ h₁ : G) :
    ⁅g, h⁆ • (tensorMod q g₁ h₁)⁻¹ =
      (tensorMod q h g)⁻¹ * (tensorMod q g₁ h₁)⁻¹ * tensorMod q h g := by
  have h1 : ⁅h, g⁆⁻¹ • tensorMod q g₁ h₁ =
      (tensorMod q h g)⁻¹ * tensorMod q g₁ h₁ * tensorMod q h g := by
    have hp := tensorMod_peiffer (q := q) h g (⁅h, g⁆⁻¹ * g₁ * ⁅h, g⁆) (⁅h, g⁆⁻¹ * h₁ * ⁅h, g⁆)
    have hs : tensorMod q (⁅h, g⁆⁻¹ * g₁ * ⁅h, g⁆) (⁅h, g⁆⁻¹ * h₁ * ⁅h, g⁆) =
        ⁅h, g⁆⁻¹ • tensorMod q g₁ h₁ := by rw [smul_tensorMod, inv_inv]
    rw [hs, smul_inv_smul] at hp
    calc
      ⁅h, g⁆⁻¹ • tensorMod q g₁ h₁
        = (tensorMod q h g)⁻¹ * (tensorMod q h g * (⁅h, g⁆⁻¹ • tensorMod q g₁ h₁) *
            (tensorMod q h g)⁻¹) * tensorMod q h g := by group
      _ = (tensorMod q h g)⁻¹ * tensorMod q g₁ h₁ * tensorMod q h g := by rw [hp]
  have hinv : (⁅h, g⁆ : G)⁻¹ = ⁅g, h⁆ := by simp only [commutatorElement_def]; group
  rw [hinv] at h1
  have h2 := congrArg (·⁻¹) h1
  rw [← smul_inv'] at h2; rw [h2]; group

/-- Five-term commutator identity in the right slot. -/
theorem tensorMod_commutator_right (a b c : G) :
    tensorMod q a ⁅b, c⁆ = (a • tensorMod q b c) * (tensorMod q b c)⁻¹ := by
  let u := b * c * b⁻¹
  have hcomm : u * c⁻¹ = ⁅b, c⁆ := by change b * c * b⁻¹ * c⁻¹ = ⁅b, c⁆; rw [commutatorElement_def]
  have hL : tensorMod q (a * b) c = tensorMod q a u * tensorMod q b c := by
    have hconj : b * (b⁻¹ * a * b) * b⁻¹ = a := by group
    calc tensorMod q (a * b) c = tensorMod q (b * (b⁻¹ * a * b)) c := by
          rw [mul_assoc, mul_inv_cancel_left]
      _ = (b • tensorMod q (b⁻¹ * a * b) c) * tensorMod q b c := tensorMod_mul_left_smul _ _ _
      _ = tensorMod q a u * tensorMod q b c := by rw [smul_tensorMod, hconj]
  have hu : tensorMod q a u = (a • tensorMod q b c) * tensorMod q a c * (tensorMod q b c)⁻¹ := by
    calc tensorMod q a u = (tensorMod q a u * tensorMod q b c) * (tensorMod q b c)⁻¹ := by group
      _ = tensorMod q (a * b) c * (tensorMod q b c)⁻¹ := by rw [← hL]
      _ = (a • tensorMod q b c) * tensorMod q a c * (tensorMod q b c)⁻¹ := by
          rw [tensorMod_mul_left_smul]
  have hrc : u • tensorMod q a c⁻¹ =
      tensorMod q b c * (tensorMod q a c)⁻¹ * (tensorMod q b c)⁻¹ := by
    rw [tensorMod_inv_right, smul_smul, hcomm, tensorMod_peiffer_inv]
  rw [← hcomm, tensorMod_mul_right_smul, hu, hrc]; group

/-- Five-term commutator identity in the left slot. -/
theorem tensorMod_commutator_left (a b c : G) :
    tensorMod q ⁅a, b⁆ c = (tensorMod q b a)⁻¹ * (c • tensorMod q b a) := by
  let u := a * b * a⁻¹
  have hcomm : u * b⁻¹ = ⁅a, b⁆ := by change a * b * a⁻¹ * b⁻¹ = ⁅a, b⁆; rw [commutatorElement_def]
  have hR : tensorMod q b (c * a) = tensorMod q b a * tensorMod q u c := by
    have hca : c * a = a * (a⁻¹ * c * a) := by group
    have hconj : a * (a⁻¹ * c * a) * a⁻¹ = c := by group
    calc tensorMod q b (c * a) = tensorMod q b (a * (a⁻¹ * c * a)) := by rw [hca]
      _ = tensorMod q b a * (a • tensorMod q b (a⁻¹ * c * a)) := tensorMod_mul_right_smul _ _ _
      _ = tensorMod q b a * tensorMod q u c := by rw [smul_tensorMod, hconj]
  have hu : tensorMod q u c = (tensorMod q b a)⁻¹ * tensorMod q b c * (c • tensorMod q b a) := by
    calc tensorMod q u c = (tensorMod q b a)⁻¹ * (tensorMod q b a * tensorMod q u c) := by group
      _ = (tensorMod q b a)⁻¹ * tensorMod q b (c * a) := by rw [← hR]
      _ = (tensorMod q b a)⁻¹ * tensorMod q b c * (c • tensorMod q b a) := by
          rw [tensorMod_mul_right_smul]; group
  have hlb : u • tensorMod q b⁻¹ c =
      (tensorMod q b a)⁻¹ * (tensorMod q b c)⁻¹ * tensorMod q b a := by
    rw [tensorMod_inv_left, smul_smul, hcomm, tensorMod_peiffer_symm_inv]
  rw [← hcomm, tensorMod_mul_left_smul, hu, hlb]; group

/-- Any element $a \in G$ acts trivially on diagonal pure tensors $b \otimes^q b$. -/
theorem tensorMod_commutator_self (a b : G) : a • tensorMod q b b = tensorMod q b b := by
  have h := tensorMod_commutator_right (q := q) a b b
  rw [commutatorElement_self, tensorMod_one_right] at h
  exact eq_of_mul_inv_eq_one h.symm

/-- Every diagonal pure tensor `tensorMod q b b` lies in the center. -/
theorem tensorMod_self_mem_center (b : G) :
    tensorMod q b b ∈ Subgroup.center (NonabelianTensorSquareMod q G) := by
  have hcent : Subgroup.centralizer {(tensorMod q b b)} = ⊤ := by
    refine tensorSquareMod_subgroup_eq_top (fun g h ↦ ?_) (fun g ↦ ?_)
    · rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
      have hp := tensorMod_peiffer (q := q) g h b b
      rw [tensorMod_commutator_self] at hp; exact (mul_inv_eq_iff_eq_mul.mp hp).symm
    · rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
      have hc := diagMod_conj_tensorMod (q := q) g b b
      have hsmul : tensorMod q (g ^ q * b * (g ^ q)⁻¹) (g ^ q * b * (g ^ q)⁻¹) =
          (g ^ q) • tensorMod q b b := rfl
      rw [hsmul, tensorMod_commutator_self] at hc; exact (mul_inv_eq_iff_eq_mul.mp hc).symm
  rw [Subgroup.mem_center_iff]; intro g
  have hg : g ∈ Subgroup.centralizer {(tensorMod q b b)} := by rw [hcent]; exact Subgroup.mem_top g
  exact (Subgroup.mem_centralizer_iff.mp hg _ rfl).symm

private lemma nablaMod_le_central_fixed :
    nablaMod q G ≤
      ({ carrier := {x | x ∈ Subgroup.center (NonabelianTensorSquareMod q G) ∧ ∀ g : G, g • x = x}
         mul_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦
           ⟨Subgroup.mul_mem _ hx1 hy1, fun g ↦ by rw [smul_mul', hx2 g, hy2 g]⟩
         one_mem' := ⟨Subgroup.one_mem _, fun g ↦ smul_one g⟩
         inv_mem' := fun ⟨hx1, hx2⟩ ↦
           ⟨Subgroup.inv_mem _ hx1, fun g ↦ by rw [smul_inv', hx2 g]⟩ } :
        Subgroup (NonabelianTensorSquareMod q G)) := by
  let N : Subgroup (NonabelianTensorSquareMod q G) :=
    { carrier := {x | x ∈ Subgroup.center (NonabelianTensorSquareMod q G) ∧ ∀ g : G, g • x = x}
      mul_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦
        ⟨Subgroup.mul_mem _ hx1 hy1, fun g ↦ by rw [smul_mul', hx2 g, hy2 g]⟩
      one_mem' := ⟨Subgroup.one_mem _, fun g ↦ smul_one g⟩
      inv_mem' := fun ⟨hx1, hx2⟩ ↦ ⟨Subgroup.inv_mem _ hx1, fun g ↦ by rw [smul_inv', hx2 g]⟩ }
  have hN : N.Normal := ⟨fun x hx z ↦ by
    have hzx : z * x * z⁻¹ = x := mul_inv_eq_of_eq_mul (Subgroup.mem_center_iff.mp hx.1 z)
    rwa [hzx]⟩
  exact Subgroup.normalClosure_le_normal (by
    rintro _ ⟨b, rfl⟩; exact ⟨tensorMod_self_mem_center b, fun g ↦ tensorMod_commutator_self g b⟩)

/-- $\nabla^q(G)$ is contained in the center of `NonabelianTensorSquareMod q G`. -/
theorem nablaMod_le_center : nablaMod q G ≤ Subgroup.center (NonabelianTensorSquareMod q G) :=
  fun _ hx ↦ (nablaMod_le_central_fixed hx).1

/-- Canonical `CommGroup` structure on `↥(nablaMod q G)`. -/
instance instCommGroupNablaMod : CommGroup ↥(nablaMod q G) :=
  { (inferInstance : Group ↥(nablaMod q G)) with
    mul_comm := fun a b ↦ Subtype.ext
      ((Subgroup.mem_center_iff.mp (nablaMod_le_center a.property) (b : _)).symm) }

/-- `↥(nablaMod q G)` is multiplicatively commutative. -/
instance instIsMulCommutative_nablaMod : IsMulCommutative ↥(nablaMod q G) := ⟨⟨mul_comm⟩⟩

/-- Every element of $\nabla^q(G)$ is fixed by the $G$-action. -/
theorem smul_eq_self_of_mem_nablaMod {x : NonabelianTensorSquareMod q G} (hx : x ∈ nablaMod q G)
    (g : G) : g • x = x := (nablaMod_le_central_fixed hx).2 g

/-- Diagonal product expansion in $G \otimes^q G$. -/
theorem tensorMod_mul_self (g g₁ : G) :
    tensorMod q (g * g₁) (g * g₁) =
      tensorMod q g g * tensorMod q g₁ g * tensorMod q g g₁ * tensorMod q g₁ g₁ := by
  have hexp : tensorMod q (g * g₁) (g * g₁) =
      (g • tensorMod q g₁ g) * tensorMod q g g * (tensorMod q g₁ g₁ * (g • tensorMod q g g₁)) := by
    calc tensorMod q (g * g₁) (g * g₁)
        = tensorMod q (g * g₁) g * (g • tensorMod q (g * g₁) g₁) := tensorMod_mul_right_smul _ _ _
      _ = (g • tensorMod q g₁ g) * tensorMod q g g *
            (g • ((g • tensorMod q g₁ g₁) * tensorMod q g g₁)) := by
          rw [tensorMod_mul_left_smul g g₁ g, tensorMod_mul_left_smul g g₁ g₁]
      _ = (g • tensorMod q g₁ g) * tensorMod q g g *
            (tensorMod q g₁ g₁ * (g • tensorMod q g g₁)) := by
          rw [tensorMod_commutator_self g g₁, smul_mul', tensorMod_commutator_self g g₁]
  have hact : g⁻¹ • tensorMod q (g * g₁) (g * g₁) =
      tensorMod q g₁ g * tensorMod q g g * (tensorMod q g₁ g₁ * tensorMod q g g₁) := by
    rw [hexp, smul_mul', smul_mul', smul_mul', inv_smul_smul, inv_smul_smul,
      tensorMod_commutator_self g⁻¹ g, tensorMod_commutator_self g⁻¹ g₁]
  rw [tensorMod_commutator_self] at hact
  have hc1 := Subgroup.mem_center_iff.mp (tensorMod_self_mem_center (q := q) g) (tensorMod q g₁ g)
  have hc2 := Subgroup.mem_center_iff.mp (tensorMod_self_mem_center (q := q) g₁) (tensorMod q g g₁)
  rw [hact, ← mul_assoc, hc1, mul_assoc (tensorMod q g g * tensorMod q g₁ g), hc2.symm, ← mul_assoc]

/-- $\Delta^q(G) \le \nabla^q(G)$. -/
theorem deltaMod_le_nablaMod : deltaMod q G ≤ nablaMod q G := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨g, h, rfl⟩
  have h1 : tensorMod q h h ∈ nablaMod q G := Subgroup.subset_normalClosure ⟨h, rfl⟩
  have h2 : tensorMod q g g ∈ nablaMod q G := Subgroup.subset_normalClosure ⟨g, rfl⟩
  have h3 : tensorMod q (h * g) (h * g) ∈ nablaMod q G :=
    Subgroup.subset_normalClosure ⟨h * g, rfl⟩
  have heq : tensorMod q g h * tensorMod q h g =
      (tensorMod q h h)⁻¹ * tensorMod q (h * g) (h * g) * (tensorMod q g g)⁻¹ := by
    rw [tensorMod_mul_self h g]; group
  rw [heq]
  exact (nablaMod q G).mul_mem ((nablaMod q G).mul_mem ((nablaMod q G).inv_mem h1) h3)
    ((nablaMod q G).inv_mem h2)

/-- $\Delta^q(G)$ is contained in the center of `NonabelianTensorSquareMod q G`. -/
theorem deltaMod_le_center : deltaMod q G ≤ Subgroup.center (NonabelianTensorSquareMod q G) :=
  deltaMod_le_nablaMod.trans nablaMod_le_center

/-- Canonical `CommGroup` structure on `↥(deltaMod q G)`. -/
instance instCommGroupDeltaMod : CommGroup ↥(deltaMod q G) :=
  { (inferInstance : Group ↥(deltaMod q G)) with
    mul_comm := fun a b ↦ Subtype.ext
      ((Subgroup.mem_center_iff.mp (deltaMod_le_center a.property) (b : _)).symm) }

/-- `↥(deltaMod q G)` is multiplicatively commutative. -/
instance instIsMulCommutative_deltaMod : IsMulCommutative ↥(deltaMod q G) := ⟨⟨mul_comm⟩⟩

/-- Every element of $\Delta^q(G)$ is fixed by the $G$-action. -/
theorem smul_eq_self_of_mem_deltaMod {x : NonabelianTensorSquareMod q G} (hx : x ∈ deltaMod q G)
    (g : G) : g • x = x := smul_eq_self_of_mem_nablaMod (deltaMod_le_nablaMod hx) g

/-- Commutator of two pure tensors:
$[g \otimes^q h, g_1 \otimes^q h_1] = [g, h] \otimes^q [g_1, h_1]$. -/
theorem commutatorElement_tensorMod (g h g₁ h₁ : G) :
    ⁅tensorMod q g h, tensorMod q g₁ h₁⁆ = tensorMod q ⁅g, h⁆ ⁅g₁, h₁⁆ := by
  rw [commutatorElement_def, tensorMod_peiffer, ← tensorMod_commutator_right]

/-- Commutator of a power-diagonal generator and a pure tensor. -/
theorem commutatorElement_diagMod_tensorMod (g g₁ h₁ : G) :
    ⁅diagMod q g, tensorMod q g₁ h₁⁆ = tensorMod q (g ^ q) ⁅g₁, h₁⁆ := by
  rw [commutatorElement_def, diagMod_conj_tensorMod]
  have hsmul : tensorMod q (g ^ q * g₁ * (g ^ q)⁻¹) (g ^ q * h₁ * (g ^ q)⁻¹) =
      (g ^ q) • tensorMod q g₁ h₁ := rfl
  rw [hsmul, ← tensorMod_commutator_right]

@[simp, grind =]
theorem diagMod_one : diagMod q (1 : G) = 1 := by
  have h := diagMod_mul (q := q) (1 : G) 1
  have hprod : ((List.range (q - 1)).map fun j : ℕ ↦
      tensorMod q (1 : G)⁻¹ (((1 : G) ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * 1 *
        ((1 : G) ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod = 1 :=
    List.prod_eq_one fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rw [inv_one, tensorMod_one_left]
  rw [mul_one, hprod, mul_one] at h; exact left_eq_mul.mp h

@[simp]
theorem tensorMod_self_pow (g : G) : (tensorMod q g g) ^ q = 1 := by
  rw [← diagMod_commutator, commutatorElement_self, diagMod_one]

/-- Every element of $\nabla^q(G)$ satisfies $x^q = 1$. -/
theorem pow_eq_one_of_mem_nablaMod {x : NonabelianTensorSquareMod q G} (hx : x ∈ nablaMod q G) :
    x ^ q = 1 := by
  let S : Subgroup (NonabelianTensorSquareMod q G) :=
    { carrier := {y | y ∈ Subgroup.center (NonabelianTensorSquareMod q G) ∧ y ^ q = 1}
      mul_mem' := fun {y z} ⟨hy1, hy2⟩ ⟨hz1, hz2⟩ ↦
        ⟨Subgroup.mul_mem _ hy1 hz1, by
          have hc : Commute y z := (Subgroup.mem_center_iff.mp hy1 z).symm
          rw [hc.mul_pow, hy2, hz2, mul_one]⟩
      one_mem' := ⟨Subgroup.one_mem _, one_pow q⟩
      inv_mem' := fun ⟨hy1, hy2⟩ ↦ ⟨Subgroup.inv_mem _ hy1, by rw [inv_pow, hy2, inv_one]⟩ }
  have hS : S.Normal := ⟨fun y hy z ↦ by
    have hzy : z * y * z⁻¹ = y := mul_inv_eq_of_eq_mul (Subgroup.mem_center_iff.mp hy.1 z)
    rwa [hzy]⟩
  exact ((Subgroup.normalClosure_le_normal (by
    rintro _ ⟨g, rfl⟩; exact ⟨tensorMod_self_mem_center g, tensorMod_self_pow g⟩) :
    nablaMod q G ≤ S) hx).2

end StructuralIdentities

/-- The exponent of $\nabla^q(G)$ divides $q$. -/
theorem exponent_nablaMod_dvd (q : ℕ) (G : Type*) [Group G] :
    Monoid.exponent ↥(nablaMod q G) ∣ q :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦ Subtype.ext
      (pow_eq_one_of_mem_nablaMod x.property)

section StructuralIdentities

variable {q : ℕ} {G : Type*} [Group G]

/-- $g^{-1} \otimes^q g = (g \otimes^q g)^{-1}$. -/
theorem tensorMod_inv_self_left (g : G) : tensorMod q g⁻¹ g = (tensorMod q g g)⁻¹ := by
  have h := tensorMod_mul_left (q := q) g g⁻¹ g
  have hg1 : g * g⁻¹ * g⁻¹ = g⁻¹ := by group
  rw [hg1, mul_inv_cancel, tensorMod_one_left, mul_inv_cancel_right] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- $g \otimes^q g^{-1} = (g \otimes^q g)^{-1}$. -/
theorem tensorMod_inv_self_right (g : G) : tensorMod q g g⁻¹ = (tensorMod q g g)⁻¹ := by
  have h := tensorMod_mul_right (q := q) g g g⁻¹
  have hg1 : g * g⁻¹ * g⁻¹ = g⁻¹ := by group
  rw [hg1, mul_inv_cancel, tensorMod_one_right, mul_inv_cancel_right] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- $g^{-1} \otimes^q g^{-1} = g \otimes^q g$. -/
theorem tensorMod_inv_inv (g : G) : tensorMod q g⁻¹ g⁻¹ = tensorMod q g g := by
  have h := tensorMod_inv_self_left (q := q) g⁻¹
  rw [inv_inv, tensorMod_inv_self_right] at h
  exact inv_inj.mp h.symm

/-- When $g$ and $h$ commute, $g \otimes^q h^n = (g \otimes^q h)^n$ for all $n \in \mathbb{Z}$. -/
theorem tensorMod_zpow_right_of_commute {g h : G} (hgh : Commute g h) (n : ℤ) :
    tensorMod q g (h ^ n) = (tensorMod q g h) ^ n := by
  have hnat : ∀ m : ℕ, tensorMod q g (h ^ m) = (tensorMod q g h) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', tensorMod_mul_right,
        show h * g * h⁻¹ = g by rw [← hgh.eq, mul_inv_cancel_right],
        show h * h ^ m * h⁻¹ = h ^ m by
          rw [(Commute.pow_right (Commute.refl h) m).eq, mul_inv_cancel_right], ih]
  cases n with
  | ofNat m => simpa using hnat m
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc]
    have hm := tensorMod_mul_right (q := q) g (h ^ (m + 1)) (h ^ (m + 1))⁻¹
    have h1 : h ^ (m + 1) * (h ^ (m + 1))⁻¹ * (h ^ (m + 1))⁻¹ = (h ^ (m + 1))⁻¹ := by group
    have h2 : h ^ (m + 1) * g * (h ^ (m + 1))⁻¹ = g := by
      rw [← (hgh.pow_right (m + 1)).eq, mul_inv_cancel_right]
    rw [h1, h2, mul_inv_cancel, tensorMod_one_right] at hm
    rw [eq_inv_of_mul_eq_one_right hm.symm, hnat (m + 1)]

/-- When $g$ and $h$ commute, $g^n \otimes^q h = (g \otimes^q h)^n$ for all $n \in \mathbb{Z}$. -/
theorem tensorMod_zpow_left_of_commute {g h : G} (hgh : Commute g h) (n : ℤ) :
    tensorMod q (g ^ n) h = (tensorMod q g h) ^ n := by
  have hnat : ∀ m : ℕ, tensorMod q (g ^ m) h = (tensorMod q g h) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ, tensorMod_mul_left,
        show g * g ^ m * g⁻¹ = g ^ m by
          rw [(Commute.pow_right (Commute.refl g) m).eq, mul_inv_cancel_right],
        show g * h * g⁻¹ = h by rw [hgh.eq, mul_inv_cancel_right], ih]
  cases n with
  | ofNat m => simpa using hnat m
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc]
    have hm := tensorMod_mul_left (q := q) (g ^ (m + 1)) (g ^ (m + 1))⁻¹ h
    have h1 : g ^ (m + 1) * (g ^ (m + 1))⁻¹ * (g ^ (m + 1))⁻¹ = (g ^ (m + 1))⁻¹ := by group
    have h2 : g ^ (m + 1) * h * (g ^ (m + 1))⁻¹ = h := by
      rw [(hgh.pow_left (m + 1)).eq, mul_inv_cancel_right]
    rw [h1, h2, mul_inv_cancel, tensorMod_one_left] at hm
    rw [eq_inv_of_mul_eq_one_left hm.symm, hnat (m + 1)]

/-- Every symmetric product `(tensorMod q g h) * (tensorMod q h g)` lies in `nablaMod q G`. -/
theorem symmProd_mem_nablaMod (g h : G) :
    tensorMod q g h * tensorMod q h g ∈ nablaMod q G :=
  deltaMod_le_nablaMod (Subgroup.subset_normalClosure ⟨g, h, rfl⟩)

end StructuralIdentities

/-- Symmetric pairing $(g, h) \mapsto (g \otimes^q h)(h \otimes^q g)$ as a bihomomorphism into
$\nabla^q(G)$. -/
def symmProdHom (q : ℕ) (G : Type*) [Group G] : G →* G →* ↥(nablaMod q G) where
  toFun g :=
    { toFun := fun h ↦ ⟨tensorMod q g h * tensorMod q h g, symmProd_mem_nablaMod g h⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun h h₁ ↦ Subtype.ext <| by
        change tensorMod q g (h * h₁) * tensorMod q (h * h₁) g =
          (tensorMod q g h * tensorMod q h g) * (tensorMod q g h₁ * tensorMod q h₁ g)
        have hm := smul_eq_self_of_mem_nablaMod (symmProd_mem_nablaMod (q := q) g h₁) h
        have hc := Subgroup.mem_center_iff.mp
          (nablaMod_le_center (symmProd_mem_nablaMod (q := q) g h₁)) (tensorMod q h g)
        rw [tensorMod_mul_right_smul, tensorMod_mul_left_smul]
        calc tensorMod q g h * (h • tensorMod q g h₁) * ((h • tensorMod q h₁ g) * tensorMod q h g)
            = tensorMod q g h * (h • (tensorMod q g h₁ * tensorMod q h₁ g)) * tensorMod q h g := by
              rw [smul_mul']; group
          _ = tensorMod q g h * ((tensorMod q g h₁ * tensorMod q h₁ g) * tensorMod q h g) := by
              rw [hm, mul_assoc]
          _ = (tensorMod q g h * tensorMod q h g) * (tensorMod q g h₁ * tensorMod q h₁ g) := by
              rw [← hc, ← mul_assoc] }
  map_one' := by ext h; simp
  map_mul' g g₁ := by
    ext h
    change tensorMod q (g * g₁) h * tensorMod q h (g * g₁) =
      (tensorMod q g h * tensorMod q h g) * (tensorMod q g₁ h * tensorMod q h g₁)
    have hm := smul_eq_self_of_mem_nablaMod (symmProd_mem_nablaMod (q := q) g₁ h) g
    have hc1 := Subgroup.mem_center_iff.mp
      (nablaMod_le_center (symmProd_mem_nablaMod (q := q) g h))
      (tensorMod q g₁ h * tensorMod q h g₁)
    rw [tensorMod_mul_left_smul, tensorMod_mul_right_smul]
    calc (g • tensorMod q g₁ h) * tensorMod q g h * (tensorMod q h g * (g • tensorMod q h g₁))
        = (g • tensorMod q g₁ h) *
            ((tensorMod q g h * tensorMod q h g) * (g • tensorMod q h g₁)) := by group
      _ = (g • tensorMod q g₁ h) *
            ((g • tensorMod q h g₁) * (tensorMod q g h * tensorMod q h g)) := by
          rw [Subgroup.mem_center_iff.mp (nablaMod_le_center (symmProd_mem_nablaMod g h)) _]
      _ = (g • (tensorMod q g₁ h * tensorMod q h g₁)) * (tensorMod q g h * tensorMod q h g) := by
          rw [smul_mul']; group
      _ = (tensorMod q g h * tensorMod q h g) * (tensorMod q g₁ h * tensorMod q h g₁) := by
          rw [hm, hc1]

section StructuralIdentities

variable {q : ℕ} {G : Type*} [Group G]

@[simp]
theorem coe_symmProdHom_apply (g h : G) :
    ((symmProdHom q G g h : ↥(nablaMod q G)) : NonabelianTensorSquareMod q G) =
      tensorMod q g h * tensorMod q h g := rfl

/-- Any pure tensor $g \otimes^q h$ commutes with its swap $h \otimes^q g$. -/
theorem commute_tensorMod_swap (g h : G) : Commute (tensorMod q g h) (tensorMod q h g) := by
  have hc := Subgroup.mem_center_iff.mp
    (deltaMod_le_center (Subgroup.subset_normalClosure ⟨g, h, rfl⟩)) (tensorMod q g h)
  exact mul_left_cancel (hc.trans (mul_assoc _ _ _))

/-- Integer-power identity for symmetric products in `NonabelianTensorSquareMod q G`. -/
theorem tensorMod_mul_swap_zpow_right (g h : G) (n : ℤ) :
    tensorMod q g (h ^ n) * tensorMod q (h ^ n) g = (tensorMod q g h * tensorMod q h g) ^ n := by
  have h1 := congrArg Subtype.val ((symmProdHom q G g).map_zpow h n)
  simpa only [coe_symmProdHom_apply, Subgroup.coe_zpow] using h1

/-- Factorization of powers of symmetric products. -/
theorem mul_zpow_tensorMod_swap (g h : G) (n : ℤ) :
    (tensorMod q g h * tensorMod q h g) ^ n = (tensorMod q g h) ^ n * (tensorMod q h g) ^ n :=
  (commute_tensorMod_swap g h).mul_zpow n

/-- For $x \in [G, G]$ and $g \in G$, $(x \otimes^q g)(g \otimes^q x) = 1$. -/
theorem tensorMod_mul_swap_eq_one_of_mem_commutator {x : G} (hx : x ∈ commutator G) (g : G) :
    tensorMod q x g * tensorMod q g x = 1 := by
  have hle : commutator G ≤ (symmProdHom q G).ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  have hmem := congrArg (fun φ : G →* ↥(nablaMod q G) ↦ (φ g : NonabelianTensorSquareMod q G))
    (MonoidHom.mem_ker.mp (hle hx))
  simpa only [coe_symmProdHom_apply, MonoidHom.one_apply, OneMemClass.coe_one] using hmem

/-- For $x \in [G, G]$, $x \otimes^q x = 1$ in $G \otimes^q G$. -/
theorem tensorMod_self_eq_one_of_mem_commutator {x : G} (hx : x ∈ commutator G) :
    tensorMod q x x = 1 := by
  let K : Subgroup G :=
    { carrier := {y | y ∈ commutator G ∧ tensorMod q y y = 1}
      mul_mem' := fun ⟨hy1, hy2⟩ ⟨hz1, hz2⟩ ↦
        ⟨(commutator G).mul_mem hy1 hz1, by
          rw [tensorMod_mul_self, hy2, hz2, one_mul, mul_one,
            tensorMod_mul_swap_eq_one_of_mem_commutator hz1]⟩
      one_mem' := ⟨(commutator G).one_mem, tensorMod_one_left 1⟩
      inv_mem' := fun ⟨hy1, hy2⟩ ↦ ⟨(commutator G).inv_mem hy1, by rw [tensorMod_inv_inv, hy2]⟩ }
  have hle : commutator G ≤ K := by
    rw [commutator_def, Subgroup.commutator_le]; intro a _ b _
    refine ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b), ?_⟩
    rw [← commutatorElement_tensorMod, commutatorElement_self]
  exact (hle hx).2

/-- Combined commutator-subgroup vanishing in $G \otimes^q G$. -/
theorem tensorMod_commutator_mem_eq_one {x : G} (hx : x ∈ commutator G) :
    tensorMod q x x = 1 ∧ ∀ g : G, tensorMod q x g * tensorMod q g x = 1 :=
  ⟨tensorMod_self_eq_one_of_mem_commutator hx, tensorMod_mul_swap_eq_one_of_mem_commutator hx⟩

private lemma two_mul_sum_range_succ (n : ℕ) :
    2 * ((List.range n).map (· + 1)).sum = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, mul_add, ih]; ring

private lemma list_prod_pow_succ_eq_pow_sum {M : Type*} [Monoid M] (x : M) (n : ℕ) :
    ((List.range n).map fun j ↦ x ^ (j + 1)).prod = x ^ (((List.range n).map (· + 1)).sum) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
    exact (pow_add x _ (n + 1)).symm

/-- For odd $q$, `diagMod q` is multiplicative on commuting elements. -/
theorem diagMod_mul_of_odd_of_commute (hq : Odd q) {g h : G} (hgh : Commute g h) :
    diagMod q (g * h) = diagMod q g * diagMod q h := by
  obtain ⟨k, rfl⟩ := hq
  have hsum : ((List.range (2 * k + 1 - 1)).map (· + 1)).sum = k * (2 * k + 1) := by
    have h2 : 2 * ((List.range (2 * k)).map (· + 1)).sum = 2 * (k * (2 * k + 1)) := by
      rw [two_mul_sum_range_succ]; ring
    simpa only [Nat.add_sub_cancel] using Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2
  have hterm : ∀ j : ℕ,
      tensorMod (2 * k + 1) g⁻¹
        ((g ^ ((1 : ℤ) - ((2 * k + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) * h *
          (g ^ ((1 : ℤ) - ((2 * k + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1)) =
        (tensorMod (2 * k + 1) g⁻¹ h) ^ (j + 1) := fun j ↦ by
    have hce := hgh.zpow_left ((1 : ℤ) - ((2 * k + 1 : ℕ) : ℤ) + ((j : ℤ) + 1))
    rw [hce.eq, mul_inv_cancel_right]
    simpa only [zpow_natCast] using
      tensorMod_zpow_right_of_commute (q := 2 * k + 1) hgh.inv_left (j + 1 : ℕ)
  have hpow : (tensorMod (2 * k + 1) g⁻¹ h) ^ (2 * k + 1) = 1 := by
    rw [← diagMod_commutator, commutatorElement_eq_one_iff_mul_comm.mpr hgh.inv_left.eq,
      diagMod_one]
  rw [diagMod_mul, List.map_congr_left (fun j _ ↦ hterm j), list_prod_pow_succ_eq_pow_sum,
    hsum, mul_comm k (2 * k + 1), pow_mul, hpow, one_pow, mul_one]

private lemma inv_commutator_smul_tensorMod (x y u v : G) :
    ⁅x, y⁆⁻¹ • tensorMod q u v = (tensorMod q x y)⁻¹ * tensorMod q u v * tensorMod q x y := by
  have hp := tensorMod_peiffer (q := q) x y (⁅x, y⁆⁻¹ * u * ⁅x, y⁆) (⁅x, y⁆⁻¹ * v * ⁅x, y⁆)
  have hs : tensorMod q (⁅x, y⁆⁻¹ * u * ⁅x, y⁆) (⁅x, y⁆⁻¹ * v * ⁅x, y⁆) =
      ⁅x, y⁆⁻¹ • tensorMod q u v := by rw [smul_tensorMod, inv_inv]
  rw [hs, smul_inv_smul] at hp
  calc ⁅x, y⁆⁻¹ • tensorMod q u v
      = (tensorMod q x y)⁻¹ * (tensorMod q x y * (⁅x, y⁆⁻¹ • tensorMod q u v) *
          (tensorMod q x y)⁻¹) * tensorMod q x y := by group
    _ = (tensorMod q x y)⁻¹ * tensorMod q u v * tensorMod q x y := by rw [hp]

private lemma inv_commutator_smul_list_prod (x y : G) (L : List (G × G)) :
    ⁅x, y⁆⁻¹ • (L.map fun p ↦ tensorMod q p.1 p.2).prod =
      (tensorMod q x y)⁻¹ * (L.map fun p ↦ tensorMod q p.1 p.2).prod * tensorMod q x y := by
  change (conjAutTensorMod q ⁅x, y⁆⁻¹).toMonoidHom (L.map fun p ↦ tensorMod q p.1 p.2).prod =
    (MulAut.conj (tensorMod q x y)⁻¹).toMonoidHom (L.map fun p ↦ tensorMod q p.1 p.2).prod
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p _ ↦ inv_commutator_smul_tensorMod x y p.1 p.2)

private lemma tensorMod_pow_diag_telescoping (x y : G) (m : ℕ) :
    tensorMod q x (y ^ (m + 1)) = (tensorMod q x y) ^ (m + 1) *
      ((List.range m).map fun j : ℕ ↦
        tensorMod q ⁅x, y⁆⁻¹ ((⁅x, y⁆ ^ (((j : ℤ) + 1) - (m : ℤ)) * y *
          (⁅x, y⁆ ^ (((j : ℤ) + 1) - (m : ℤ)))⁻¹) ^ (j + 1))).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    set a : G := ⁅x, y⁆
    have hxy : y * x * y⁻¹ = a⁻¹ * x := by dsimp [a]; rw [commutatorElement_def]; group
    set P : NonabelianTensorSquareMod q G := ((List.range m).map fun j : ℕ ↦
      tensorMod q a⁻¹ ((a ^ (((j : ℤ) + 1) - (m : ℤ)) * y *
        (a ^ (((j : ℤ) + 1) - (m : ℤ)))⁻¹) ^ (j + 1))).prod
    have haP : a⁻¹ • P = (tensorMod q x y)⁻¹ * P * tensorMod q x y := by
      dsimp [P]
      have hmap : ((List.range m).map fun j : ℕ ↦
          tensorMod q a⁻¹ ((a ^ (((j : ℤ) + 1) - (m : ℤ)) * y *
            (a ^ (((j : ℤ) + 1) - (m : ℤ)))⁻¹) ^ (j + 1))).prod =
          (((List.range m).map fun j : ℕ ↦
            (a⁻¹, (a ^ (((j : ℤ) + 1) - (m : ℤ)) * y *
              (a ^ (((j : ℤ) + 1) - (m : ℤ)))⁻¹) ^ (j + 1))).map
            fun p ↦ tensorMod q p.1 p.2).prod := by rw [List.map_map]; rfl
      rw [hmap]; exact inv_commutator_smul_list_prod x y _
    have hsmul_pow : a⁻¹ • (tensorMod q x y) ^ (m + 1) =
        (tensorMod q x y)⁻¹ * (tensorMod q x y) ^ (m + 1) * tensorMod q x y := by
      change (conjAutTensorMod q a⁻¹).toMonoidHom ((tensorMod q x y) ^ (m + 1)) =
        (MulAut.conj (tensorMod q x y)⁻¹).toMonoidHom ((tensorMod q x y) ^ (m + 1))
      rw [map_pow, map_pow]
      exact congrArg (· ^ (m + 1)) (inv_commutator_smul_tensorMod x y x y)
    have hsmul_ih : a⁻¹ • tensorMod q x (y ^ (m + 1)) =
        (tensorMod q x y)⁻¹ * tensorMod q x (y ^ (m + 1)) * tensorMod q x y := by
      rw [ih, smul_mul', hsmul_pow, haP]; group
    have hstep : tensorMod q x (y ^ (m + 2)) =
        tensorMod q x (y ^ (m + 1)) * tensorMod q x y * tensorMod q a⁻¹ (y ^ (m + 1)) := by
      rw [pow_succ', tensorMod_mul_right_smul, smul_tensorMod,
        show y * (y ^ (m + 1)) * y⁻¹ = y ^ (m + 1) by
          rw [(Commute.pow_right (Commute.refl y) (m + 1)).eq, mul_inv_cancel_right],
        hxy, tensorMod_mul_left_smul, hsmul_ih]; group
    have hsmul_P : a⁻¹ • P = ((List.range m).map fun j : ℕ ↦
        tensorMod q a⁻¹ ((a ^ (((j : ℤ) + 1) - ((m + 1 : ℕ) : ℤ)) * y *
          (a ^ (((j : ℤ) + 1) - ((m + 1 : ℕ) : ℤ)))⁻¹) ^ (j + 1))).prod := by
      dsimp [P]; change (conjAutTensorMod q a⁻¹).toMonoidHom _ = _
      rw [map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
      change a⁻¹ • tensorMod q a⁻¹ _ = _
      rw [smul_tensorMod]
      have h1 : a⁻¹ * a⁻¹ * a⁻¹⁻¹ = a⁻¹ := by group
      have h2 : a⁻¹ * a ^ (((j : ℤ) + 1) - (m : ℤ)) =
          a ^ (((j : ℤ) + 1) - ((m + 1 : ℕ) : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add]; congr 1; push_cast; omega
      have h3 : (a ^ (((j : ℤ) + 1) - (m : ℤ)))⁻¹ * a =
          (a ^ (((j : ℤ) + 1) - ((m + 1 : ℕ) : ℤ)))⁻¹ := by
        rw [← zpow_neg, ← zpow_add_one, ← zpow_neg]; congr 2; push_cast; omega
      have harg : a⁻¹ * (a ^ (((j : ℤ) + 1) - (m : ℤ)) * y *
            (a ^ (((j : ℤ) + 1) - (m : ℤ)))⁻¹) * a⁻¹⁻¹ =
          a ^ (((j : ℤ) + 1) - ((m + 1 : ℕ) : ℤ)) * y *
            (a ^ (((j : ℤ) + 1) - ((m + 1 : ℕ) : ℤ)))⁻¹ := by
        calc a⁻¹ * (a ^ (((j : ℤ) + 1) - (m : ℤ)) * y *
                (a ^ (((j : ℤ) + 1) - (m : ℤ)))⁻¹) * a⁻¹⁻¹
            = (a⁻¹ * a ^ (((j : ℤ) + 1) - (m : ℤ))) * y *
                ((a ^ (((j : ℤ) + 1) - (m : ℤ)))⁻¹ * a) := by group
          _ = _ := by rw [h2, h3]
      rw [h1, ← conj_pow, harg]; simp only [Nat.cast_add, Nat.cast_one]
    have hswap : P * tensorMod q x y = tensorMod q x y * (a⁻¹ • P) := by rw [haP]; group
    rw [hstep, ih, mul_assoc ((tensorMod q x y) ^ (m + 1)), hswap, ← mul_assoc,
      ← pow_succ, mul_assoc ((tensorMod q x y) ^ (m + 2)), hsmul_P,
      List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    congr 2; simp only [Nat.cast_add, Nat.cast_one, sub_self, zpow_zero, one_mul, inv_one, mul_one]

/-- Conjugation action of $x \in G$ on `diagMod q y`:
$x \cdot \{y\} = (x \otimes^q y^q) \{y\}$. -/
theorem smul_diagMod_eq (x y : G) : x • diagMod q y = tensorMod q x (y ^ q) * diagMod q y := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have ht := tensorMod_pow_diag_telescoping (q := q) x y (q - 1)
    rw [Nat.sub_add_cancel hq, ← diagMod_commutator] at ht
    have hconj : ⁅x, y⁆ * y = x * y * x⁻¹ := by rw [commutatorElement_def]; group
    have hd := diagMod_mul (q := q) ⁅x, y⁆ y
    rw [hconj] at hd
    have hlist : ((List.range (q - 1)).map fun j : ℕ ↦
        tensorMod q ⁅x, y⁆⁻¹ ((⁅x, y⁆ ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)) * y *
          (⁅x, y⁆ ^ ((1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1)))⁻¹) ^ (j + 1))).prod =
        ((List.range (q - 1)).map fun j : ℕ ↦
          tensorMod q ⁅x, y⁆⁻¹ ((⁅x, y⁆ ^ (((j : ℤ) + 1) - ((q - 1 : ℕ) : ℤ)) * y *
            (⁅x, y⁆ ^ (((j : ℤ) + 1) - ((q - 1 : ℕ) : ℤ)))⁻¹) ^ (j + 1))).prod :=
      congrArg List.prod (List.map_congr_left fun j _ ↦ by
        have hexp : (1 : ℤ) - (q : ℤ) + ((j : ℤ) + 1) =
            ((j : ℤ) + 1) - ((q - 1 : ℕ) : ℤ) := by omega
        rw [hexp])
    rw [smul_diagMod, hd, hlist, ← ht]

/-- `etaPre q G` is a precrossed module under `conjAutTensorMod`. -/
instance instIsPrecrossedModuleEtaPre : IsPrecrossedModule (etaPre q G) where
  bdy_smul x t := DFunLike.congr_fun (tensorMod_hom_ext
    (fun g h ↦ by
      change etaPre q G (x • tensorMod q g h) = x * etaPre q G (tensorMod q g h) * x⁻¹
      rw [smul_tensorMod, etaPre_tensorMod, etaPre_tensorMod, conjugate_commutatorElement])
    (fun g ↦ by
      change etaPre q G (x • diagMod q g) = x * etaPre q G (diagMod q g) * x⁻¹
      rw [smul_diagMod, etaPre_diagMod, etaPre_diagMod, conj_pow]) :
    (etaPre q G).comp (conjAutTensorMod q x).toMonoidHom =
      (MulAut.conj x).toMonoidHom.comp (etaPre q G)) t

/-- `etaPre q G` is a crossed module under `conjAutTensorMod`. -/
instance instIsCrossedModuleEtaPre : IsCrossedModule (etaPre q G) where
  peiffer t s := DFunLike.congr_fun (DFunLike.congr_fun (tensorMod_hom_ext
    (fun g h ↦ MulEquiv.ext fun w ↦ DFunLike.congr_fun (tensorMod_hom_ext
      (fun g₁ h₁ ↦ by
        change etaPre q G (tensorMod q g h) • tensorMod q g₁ h₁ =
          tensorMod q g h * tensorMod q g₁ h₁ * (tensorMod q g h)⁻¹
        rw [etaPre_tensorMod, tensorMod_peiffer])
      (fun g₁ ↦ by
        change etaPre q G (tensorMod q g h) • diagMod q g₁ =
          tensorMod q g h * diagMod q g₁ * (tensorMod q g h)⁻¹
        rw [etaPre_tensorMod, smul_diagMod_eq]
        have hinv : tensorMod q ⁅g, h⁆ (g₁ ^ q) = (tensorMod q (g₁ ^ q) ⁅g, h⁆)⁻¹ :=
          eq_inv_of_mul_eq_one_left (tensorMod_mul_swap_eq_one_of_mem_commutator
            (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)) _)
        rw [hinv, ← commutatorElement_diagMod_tensorMod g₁ g h]; group) :
      (conjAutTensorMod q (etaPre q G (tensorMod q g h))).toMonoidHom =
        (MulAut.conj (tensorMod q g h)).toMonoidHom) w)
    (fun g ↦ MulEquiv.ext fun w ↦ DFunLike.congr_fun (tensorMod_hom_ext
      (fun g₁ h₁ ↦ by
        change etaPre q G (diagMod q g) • tensorMod q g₁ h₁ =
          diagMod q g * tensorMod q g₁ h₁ * (diagMod q g)⁻¹
        rw [etaPre_diagMod, smul_tensorMod, diagMod_conj_tensorMod])
      (fun g₁ ↦ by
        change etaPre q G (diagMod q g) • diagMod q g₁ =
          diagMod q g * diagMod q g₁ * (diagMod q g)⁻¹
        rw [etaPre_diagMod, smul_diagMod_eq, ← commutatorElement_diagMod]; group) :
      (conjAutTensorMod q (etaPre q G (diagMod q g))).toMonoidHom =
        (MulAut.conj (diagMod q g)).toMonoidHom) w) :
    (conjAutTensorMod q).comp (etaPre q G) =
      MulAut.conj (G := NonabelianTensorSquareMod q G)) t) s

end StructuralIdentities

end Group.NonabelianTensorMod
