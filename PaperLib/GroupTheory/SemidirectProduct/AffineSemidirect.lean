module

public import PaperLib.GroupTheory.SemidirectProduct.LeviDecomposition

/-!
# Affine Semidirect Product Group and Canonical Levi Decomposition

This module constructs the concrete affine semidirect product group $H \ltimes V$ of a
multiplicative group $H$ acting by distributive automorphisms on an additive commutative group $V$
with group law $(h_1, v_1) \cdot (h_2, v_2) = (h_1 h_2,\; v_1 + h_1 \cdot v_2)$, establishes its
canonical Levi subgroup $L_0(H, V) \simeq* H$, unipotent radical subgroup
$U_0(H, V) \simeq* \mathrm{Multiplicative}\, V$, multiplicative equivalence with Mathlib's external
`SemidirectProduct`, `LeviDecomposition`, and non-abelian `[Nontrivial]` witnesses on
$\mathbb{Z}^\times \ltimes \mathbb{Z}$.

## Main declarations

- `AffineSemidirectGroup`, `AffineSemidirectGroup.instNontrivialLeft`,
  `AffineSemidirectGroup.instNontrivialRight`: concrete affine semidirect product $H \ltimes V$
  with components `levi : H` and `rad : V`, nontrivial whenever one factor is nontrivial and the
  other is nonempty.
- `AffineSemidirectGroup.unipotentInclusion`: canonical injective one-parameter subgroup
  $v \mapsto (1, v)$ into `AffineSemidirectGroup H V`.
- `AffineSemidirectGroup.leviSubgroup`, `AffineSemidirectGroup.leviSubgroupMulEquiv`,
  `AffineSemidirectGroup.unipotentSubgroup`, `AffineSemidirectGroup.unipotentSubgroupMulEquiv`:
  the Levi subgroup $H \times \{0\} \simeq* H$ and unipotent radical subgroup
  $\{1\} \times V \simeq* \mathrm{Multiplicative}\, V$.
- `AffineSemidirectGroup.mulAutMultiplicativeHom`,
  `AffineSemidirectGroup.equivSemidirectProduct`: canonical multiplicative equivalence
  $H \ltimes V \simeq* \mathrm{Multiplicative}\, V \rtimes H$.
- `AffineSemidirectGroup.leviDecomposition`,
  `AffineSemidirectGroup.unipotentSubgroup_isGeneratedByUnipotent`: Levi decomposition of
  $H \ltimes V$ and generation of its unipotent radical by `{unipotentInclusion}`.
- `AffineSemidirectGroup.not_commute_intUnits_int`, `exists_isOneParameterSubgroup`,
  `exists_isGeneratedByUnipotentOneParameterSubgroups`, `exists_leviDecomposition`: non-abelian
  `[Nontrivial]` witnesses on $\mathbb{Z}^\times \ltimes \mathbb{Z}$.
-/

@[expose] public section

section AffineSemidirectProduct

open PaperLib

/-- The concrete semidirect product group $H \ltimes V$ of a multiplicative group $H$ acting by
distributive automorphisms on an additive commutative group $V$, with group law
$(h_1, v_1) \cdot (h_2, v_2) = (h_1 h_2, v_1 + h_1 \cdot v_2)$. -/
@[ext]
structure AffineSemidirectGroup (H V : Type*) where
  /-- The Levi component in $H$. -/
  levi : H
  /-- The translation component in the abelian unipotent radical $V$. -/
  rad : V

namespace AffineSemidirectGroup

variable {H V : Type*}

/-- Identity element $(1, 0)$ of `AffineSemidirectGroup`. -/
instance instOne [One H] [Zero V] : One (AffineSemidirectGroup H V) :=
  ⟨⟨1, 0⟩⟩

/-- The Levi component of the identity element $1 \in H \ltimes V$ is $1$. -/
@[simp, grind =]
lemma one_levi [One H] [Zero V] : (1 : AffineSemidirectGroup H V).levi = 1 := rfl

/-- The unipotent radical component of the identity element $1 \in H \ltimes V$ is $0$. -/
@[simp, grind =]
lemma one_rad [One H] [Zero V] : (1 : AffineSemidirectGroup H V).rad = 0 := rfl

/-- The canonical unipotent inclusion map $v \mapsto (1, v)$ from $V$ into
`AffineSemidirectGroup H V`. -/
def unipotentInclusion [One H] (v : V) : AffineSemidirectGroup H V :=
  ⟨1, v⟩

/-- Definitional unfolding of `AffineSemidirectGroup.unipotentInclusion`. -/
lemma unipotentInclusion_def [One H] (v : V) :
    unipotentInclusion (H := H) v = ⟨1, v⟩ :=
  rfl

/-- The Levi component of `AffineSemidirectGroup.unipotentInclusion` is $1$. -/
@[simp, grind =]
lemma unipotentInclusion_levi [One H] (v : V) :
    (unipotentInclusion v : AffineSemidirectGroup H V).levi = 1 := rfl

/-- The radical component of `AffineSemidirectGroup.unipotentInclusion` is $v$. -/
@[simp, grind =]
lemma unipotentInclusion_rad [One H] (v : V) :
    (unipotentInclusion v : AffineSemidirectGroup H V).rad = v := rfl

/-- Let $H$ be a type equipped with an identity element $1$ and $V$ be any type. Then the canonical
unipotent inclusion `AffineSemidirectGroup.unipotentInclusion` sending $v \mapsto (1, v)$ into
`AffineSemidirectGroup H V` is injective. -/
theorem injective_unipotentInclusion [One H] :
    Function.Injective (unipotentInclusion (H := H) (V := V)) :=
  fun _ _ h ↦ congr_arg AffineSemidirectGroup.rad h

/-- When $H$ is nontrivial and $V$ is nonempty, `AffineSemidirectGroup H V` is nontrivial. -/
instance instNontrivialLeft [Nontrivial H] [Nonempty V] :
    Nontrivial (AffineSemidirectGroup H V) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨h₁, h₂, hh⟩ := exists_pair_ne H
  exact ⟨⟨h₁, v⟩, ⟨h₂, v⟩, fun heq ↦ hh (congr_arg AffineSemidirectGroup.levi heq)⟩

/-- When $H$ is nonempty and $V$ is nontrivial, `AffineSemidirectGroup H V` is nontrivial. -/
instance instNontrivialRight [Nonempty H] [Nontrivial V] :
    Nontrivial (AffineSemidirectGroup H V) := by
  obtain ⟨h⟩ := ‹Nonempty H›
  obtain ⟨v₁, v₂, hv⟩ := exists_pair_ne V
  exact ⟨⟨h, v₁⟩, ⟨h, v₂⟩, fun heq ↦ hv (congr_arg AffineSemidirectGroup.rad heq)⟩

variable [Group H] [AddCommGroup V] [DistribMulAction H V]

/-- Multiplication $(h_1, v_1) \cdot (h_2, v_2) = (h_1 h_2, v_1 + h_1 \cdot v_2)$ on
`AffineSemidirectGroup H V`. -/
instance instMul : Mul (AffineSemidirectGroup H V) :=
  ⟨fun g₁ g₂ ↦ ⟨g₁.levi * g₂.levi, g₁.rad + g₁.levi • g₂.rad⟩⟩

/-- Inverse $(h, v)^{-1} = (h^{-1}, -(h^{-1} \cdot v))$ on `AffineSemidirectGroup H V`. -/
instance instInv : Inv (AffineSemidirectGroup H V) :=
  ⟨fun g ↦ ⟨g.levi⁻¹, -(g.levi⁻¹ • g.rad)⟩⟩

/-- The Levi component of a product $g_1 g_2 \in H \ltimes V$ is
`g₁.levi * g₂.levi`. -/
@[simp, grind =]
lemma mul_levi (g₁ g₂ : AffineSemidirectGroup H V) :
    (g₁ * g₂).levi = g₁.levi * g₂.levi := rfl

/-- The unipotent radical component of a product $g_1 g_2 \in H \ltimes V$ is
`g₁.rad + g₁.levi • g₂.rad`. -/
@[simp, grind =]
lemma mul_rad (g₁ g₂ : AffineSemidirectGroup H V) :
    (g₁ * g₂).rad = g₁.rad + g₁.levi • g₂.rad := rfl

/-- The Levi component of the inverse $g^{-1} \in H \ltimes V$ is `g.levi⁻¹`. -/
@[simp, grind =]
lemma inv_levi (g : AffineSemidirectGroup H V) :
    g⁻¹.levi = g.levi⁻¹ := rfl

/-- The unipotent radical component of the inverse $g^{-1} \in H \ltimes V$ is
`-(g.levi⁻¹ • g.rad)`. -/
@[simp, grind =]
lemma inv_rad (g : AffineSemidirectGroup H V) :
    g⁻¹.rad = -(g.levi⁻¹ • g.rad) := rfl

/-- Group structure on the semidirect product `AffineSemidirectGroup H V`. -/
instance instGroup : Group (AffineSemidirectGroup H V) where
  mul_assoc a b c := by
    ext
    · exact mul_assoc a.levi b.levi c.levi
    · simp only [mul_rad, mul_levi, smul_add, mul_smul, add_assoc]
  one_mul a := by
    ext <;> simp
  mul_one a := by
    ext <;> simp
  inv_mul_cancel a := by
    ext <;> simp

variable (H V) in
/-- The Levi subgroup $L_0(H, V) = H \times \{0\} \le H \ltimes V$. -/
def leviSubgroup : Subgroup (AffineSemidirectGroup H V) where
  carrier := {g | g.rad = 0}
  one_mem' := rfl
  mul_mem' {a b} (ha : a.rad = 0) (hb : b.rad = 0) := by
    rw [Set.mem_ofPred_eq, mul_rad, ha, hb, smul_zero, add_zero]
  inv_mem' {a} (ha : a.rad = 0) := by
    rw [Set.mem_ofPred_eq, inv_rad, ha, smul_zero, neg_zero]

variable (H V) in
/-- Definitional unfolding of `AffineSemidirectGroup.leviSubgroup`. -/
lemma leviSubgroup_def :
    leviSubgroup H V =
      { carrier := {g | g.rad = 0}
        one_mem' := rfl
        mul_mem' := fun {a b} (ha : a.rad = 0) (hb : b.rad = 0) ↦ by
          rw [Set.mem_ofPred_eq, mul_rad, ha, hb, smul_zero, add_zero]
        inv_mem' := fun {a} (ha : a.rad = 0) ↦ by
          rw [Set.mem_ofPred_eq, inv_rad, ha, smul_zero, neg_zero] } :=
  rfl

/-- Membership in `AffineSemidirectGroup.leviSubgroup`. -/
@[simp, grind =]
lemma mem_leviSubgroup_iff {g : AffineSemidirectGroup H V} :
    g ∈ leviSubgroup H V ↔ g.rad = 0 := Iff.rfl

variable (H V) in
/-- Canonical multiplicative isomorphism $L_0(H, V) \simeq* H$ between
`AffineSemidirectGroup.leviSubgroup` and $H$. -/
def leviSubgroupMulEquiv : leviSubgroup H V ≃* H where
  toFun g := g.val.levi
  invFun h := ⟨⟨h, 0⟩, rfl⟩
  left_inv g := by
    ext
    · rfl
    · exact g.property.symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (H V) in
/-- Definitional unfolding of `AffineSemidirectGroup.leviSubgroupMulEquiv`. -/
lemma leviSubgroupMulEquiv_def :
    leviSubgroupMulEquiv H V =
      { toFun := fun g ↦ g.val.levi
        invFun := fun h ↦ ⟨⟨h, 0⟩, rfl⟩
        left_inv := fun g ↦ by
          ext
          · rfl
          · exact g.property.symm
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluation of `AffineSemidirectGroup.leviSubgroupMulEquiv`. -/
@[simp, grind =]
lemma leviSubgroupMulEquiv_apply (g : leviSubgroup H V) :
    leviSubgroupMulEquiv H V g = g.val.levi := rfl

/-- Evaluation of the inverse of `AffineSemidirectGroup.leviSubgroupMulEquiv`. -/
@[simp, grind =]
lemma leviSubgroupMulEquiv_symm_apply (h : H) :
    (leviSubgroupMulEquiv H V).symm h = ⟨⟨h, 0⟩, rfl⟩ := rfl

/-- Coercion to `AffineSemidirectGroup H V` of the inverse of
`AffineSemidirectGroup.leviSubgroupMulEquiv`. -/
lemma coe_leviSubgroupMulEquiv_symm_apply (h : H) :
    ((leviSubgroupMulEquiv H V).symm h : AffineSemidirectGroup H V) = ⟨h, 0⟩ := rfl

variable (H V) in
/-- The abelian unipotent radical subgroup $U_0(H, V) = \{1\} \times V \le H \ltimes V$. -/
def unipotentSubgroup : Subgroup (AffineSemidirectGroup H V) where
  carrier := {g | g.levi = 1}
  one_mem' := rfl
  mul_mem' {a b} (ha : a.levi = 1) (hb : b.levi = 1) := by
    rw [Set.mem_ofPred_eq, mul_levi, ha, hb, mul_one]
  inv_mem' {a} (ha : a.levi = 1) := by
    rw [Set.mem_ofPred_eq, inv_levi, ha, inv_one]

variable (H V) in
/-- Definitional unfolding of `AffineSemidirectGroup.unipotentSubgroup`. -/
lemma unipotentSubgroup_def :
    unipotentSubgroup H V =
      { carrier := {g | g.levi = 1}
        one_mem' := rfl
        mul_mem' := fun {a b} (ha : a.levi = 1) (hb : b.levi = 1) ↦ by
          rw [Set.mem_ofPred_eq, mul_levi, ha, hb, mul_one]
        inv_mem' := fun {a} (ha : a.levi = 1) ↦ by
          rw [Set.mem_ofPred_eq, inv_levi, ha, inv_one] } :=
  rfl

/-- Membership in `AffineSemidirectGroup.unipotentSubgroup`. -/
@[simp, grind =]
lemma mem_unipotentSubgroup_iff {g : AffineSemidirectGroup H V} :
    g ∈ unipotentSubgroup H V ↔ g.levi = 1 := Iff.rfl

variable (H V) in
/-- Canonical multiplicative isomorphism $U_0(H, V) \simeq* \mathrm{Multiplicative}\, V$ between
`AffineSemidirectGroup.unipotentSubgroup` and `Multiplicative V`. -/
def unipotentSubgroupMulEquiv : unipotentSubgroup H V ≃* Multiplicative V where
  toFun u := Multiplicative.ofAdd u.val.rad
  invFun v := ⟨⟨1, Multiplicative.toAdd v⟩, rfl⟩
  left_inv u := by
    ext
    · exact u.property.symm
    · rfl
  right_inv _ := rfl
  map_mul' u₁ u₂ := by
    have hu₁ : u₁.val.levi = 1 := u₁.property
    rw [Subgroup.coe_mul, mul_rad, hu₁, one_smul, ofAdd_add]

variable (H V) in
/-- Definitional unfolding of `AffineSemidirectGroup.unipotentSubgroupMulEquiv`. -/
lemma unipotentSubgroupMulEquiv_def :
    unipotentSubgroupMulEquiv H V =
      { toFun := fun u ↦ Multiplicative.ofAdd u.val.rad
        invFun := fun v ↦ ⟨⟨1, Multiplicative.toAdd v⟩, rfl⟩
        left_inv := fun u ↦ by
          ext
          · exact u.property.symm
          · rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun u₁ u₂ ↦ by
          have hu₁ : u₁.val.levi = 1 := u₁.property
          rw [Subgroup.coe_mul, mul_rad, hu₁, one_smul, ofAdd_add] } :=
  rfl

/-- Evaluation of `AffineSemidirectGroup.unipotentSubgroupMulEquiv`. -/
@[simp, grind =]
lemma unipotentSubgroupMulEquiv_apply (u : unipotentSubgroup H V) :
    unipotentSubgroupMulEquiv H V u = Multiplicative.ofAdd u.val.rad := rfl

/-- Evaluation of the inverse of `AffineSemidirectGroup.unipotentSubgroupMulEquiv`. -/
@[simp, grind =]
lemma unipotentSubgroupMulEquiv_symm_apply (v : Multiplicative V) :
    (unipotentSubgroupMulEquiv H V).symm v = ⟨⟨1, Multiplicative.toAdd v⟩, rfl⟩ := rfl

/-- Coercion to `AffineSemidirectGroup H V` of the inverse of
`AffineSemidirectGroup.unipotentSubgroupMulEquiv`. -/
lemma coe_unipotentSubgroupMulEquiv_symm_apply (v : Multiplicative V) :
    ((unipotentSubgroupMulEquiv H V).symm v : AffineSemidirectGroup H V) =
      ⟨1, Multiplicative.toAdd v⟩ := rfl

/-- The semidirect product $H \ltimes V$ satisfies `LeviDecomposition` with respect to
`AffineSemidirectGroup.leviSubgroup` and `AffineSemidirectGroup.unipotentSubgroup`. -/
theorem leviDecomposition :
    LeviDecomposition (leviSubgroup H V) (unipotentSubgroup H V) := by
  rw [leviDecomposition_iff]
  refine ⟨⟨fun u hu g ↦ ?_⟩, ?_, fun g ↦ ?_⟩
  · rw [mem_unipotentSubgroup_iff] at hu ⊢
    simp [hu]
  · rw [eq_bot_iff]
    rintro g ⟨hgL, hgU⟩
    rw [Subgroup.mem_bot]
    ext
    · exact hgU
    · exact hgL
  · refine ⟨⟨g.levi, 0⟩, rfl, ⟨1, g.levi⁻¹ • g.rad⟩, rfl, ?_⟩
    ext
    · simp
    · simp [smul_smul]

/-- The Levi factor of $g = (h, v) \in H \ltimes V$ under `AffineSemidirectGroup.leviDecomposition`
is $(h, 0)$. -/
@[simp]
lemma coe_leviFactor (g : AffineSemidirectGroup H V) :
    ((leviDecomposition (H := H) (V := V)).leviFactor g : AffineSemidirectGroup H V) =
      ⟨g.levi, 0⟩ := by
  refine (leviDecomposition (H := H) (V := V)).leviFactor_eq_of_mul_eq
    (l := ⟨g.levi, 0⟩) (u := ⟨1, g.levi⁻¹ • g.rad⟩) rfl rfl ?_
  ext <;> simp [smul_smul]

/-- The unipotent factor of $g = (h, v) \in H \ltimes V$ under
`AffineSemidirectGroup.leviDecomposition` is $(1, h^{-1} \cdot v)$. -/
@[simp]
lemma coe_unipotentFactor (g : AffineSemidirectGroup H V) :
    ((leviDecomposition (H := H) (V := V)).unipotentFactor g : AffineSemidirectGroup H V) =
      ⟨1, g.levi⁻¹ • g.rad⟩ := by
  refine (leviDecomposition (H := H) (V := V)).unipotentFactor_eq_of_mul_eq
    (l := ⟨g.levi, 0⟩) (u := ⟨1, g.levi⁻¹ • g.rad⟩) rfl rfl ?_
  ext <;> simp [smul_smul]

/-- The canonical unipotent inclusion $v \mapsto (1, v)$ into `AffineSemidirectGroup H V` is a
one-parameter subgroup. -/
theorem isOneParameterSubgroup_unipotentInclusion :
    IsOneParameterSubgroup (unipotentInclusion (H := H) (V := V)) := by
  rw [isOneParameterSubgroup_iff]
  refine ⟨rfl, fun v₁ v₂ ↦ ?_⟩
  ext <;> simp

/-- The unipotent radical subgroup `AffineSemidirectGroup.unipotentSubgroup` is generated by the
singleton family consisting of `AffineSemidirectGroup.unipotentInclusion`. -/
theorem unipotentSubgroup_isGeneratedByUnipotent :
    IsGeneratedByUnipotentOneParameterSubgroups
      {unipotentInclusion (H := H) (V := V)} (unipotentSubgroup H V) := by
  rw [isGeneratedByUnipotentOneParameterSubgroups_iff_le]
  intro g hg
  rw [mem_unipotentSubgroup_iff] at hg
  have hrange :
      Set.range (unipotentInclusion (H := H) (V := V)) ⊆ (unipotentSubgroup H V : Set _) := by
    rintro _ ⟨v, rfl⟩
    exact rfl
  have hg_eq : unipotentInclusion (H := H) g.rad = g := by
    ext
    · exact hg.symm
    · rfl
  rw [← hg_eq]
  exact mem_unipotentGeneratedSubgroup_of_mem_range
    (𝒰 := {unipotentInclusion (H := H) (V := V)}) (Set.mem_singleton _)
    isOneParameterSubgroup_unipotentInclusion hrange g.rad

/-- Let $H$ be a nontrivial multiplicative group acting by distributive automorphisms on an
additive commutative group $V$. Then the Levi subgroup `AffineSemidirectGroup.leviSubgroup` of
`AffineSemidirectGroup H V` is non-bot. -/
theorem leviSubgroup_ne_bot [Nontrivial H] :
    leviSubgroup H V ≠ ⊥ := by
  intro hbot
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  have hmem :
      (⟨h, 0⟩ : AffineSemidirectGroup H V) ∈ (⊥ : Subgroup (AffineSemidirectGroup H V)) := by
    rw [← hbot]
    exact rfl
  rw [Subgroup.mem_bot] at hmem
  exact hh (congr_arg AffineSemidirectGroup.levi hmem)

/-- When $V$ is nontrivial, the unipotent radical subgroup
`AffineSemidirectGroup.unipotentSubgroup` is non-bot. -/
theorem unipotentSubgroup_ne_bot [Nontrivial V] :
    unipotentSubgroup H V ≠ ⊥ := by
  intro hbot
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hmem :
      (⟨1, v⟩ : AffineSemidirectGroup H V) ∈ (⊥ : Subgroup (AffineSemidirectGroup H V)) := by
    rw [← hbot]
    exact rfl
  rw [Subgroup.mem_bot] at hmem
  exact hv (congr_arg AffineSemidirectGroup.rad hmem)

variable (H V) in
/-- Group homomorphism $H \to* \mathrm{MulAut}(\mathrm{Multiplicative}\, V)$ induced by the
distributive action of $H$ on $V$. -/
def mulAutMultiplicativeHom : H →* MulAut (Multiplicative V) where
  toFun h :=
    { toFun x := Multiplicative.ofAdd (h • Multiplicative.toAdd x)
      invFun x := Multiplicative.ofAdd (h⁻¹ • Multiplicative.toAdd x)
      left_inv x := by simp [inv_smul_smul]
      right_inv x := by simp [smul_inv_smul]
      map_mul' x y := by simp [toAdd_mul, smul_add, ofAdd_add] }
  map_one' := by ext x; simp
  map_mul' h₁ h₂ := by ext x; simp [mul_smul]

variable (H V) in
/-- Definitional unfolding of `AffineSemidirectGroup.mulAutMultiplicativeHom`. -/
lemma mulAutMultiplicativeHom_def :
    mulAutMultiplicativeHom H V =
      { toFun := fun h ↦
          { toFun := fun x ↦ Multiplicative.ofAdd (h • Multiplicative.toAdd x)
            invFun := fun x ↦ Multiplicative.ofAdd (h⁻¹ • Multiplicative.toAdd x)
            left_inv := fun x ↦ by simp [inv_smul_smul]
            right_inv := fun x ↦ by simp [smul_inv_smul]
            map_mul' := fun x y ↦ by simp [toAdd_mul, smul_add, ofAdd_add] }
        map_one' := by ext x; simp
        map_mul' := fun h₁ h₂ ↦ by ext x; simp [mul_smul] } :=
  rfl

/-- Evaluation of `AffineSemidirectGroup.mulAutMultiplicativeHom` on $h \in H$ and
$x \in \mathrm{Multiplicative}\, V$. -/
@[simp, grind =]
lemma mulAutMultiplicativeHom_apply (h : H) (x : Multiplicative V) :
    mulAutMultiplicativeHom H V h x = Multiplicative.ofAdd (h • Multiplicative.toAdd x) :=
  rfl

variable (H V) in
/-- Canonical multiplicative isomorphism between `AffineSemidirectGroup H V` and Mathlib's
`SemidirectProduct` $\mathrm{Multiplicative}\, V \rtimes H$. -/
def equivSemidirectProduct :
    AffineSemidirectGroup H V ≃* Multiplicative V ⋊[mulAutMultiplicativeHom H V] H where
  toFun g := ⟨Multiplicative.ofAdd g.rad, g.levi⟩
  invFun p := ⟨p.right, Multiplicative.toAdd p.left⟩
  left_inv g := by ext <;> rfl
  right_inv p := by ext <;> rfl
  map_mul' g₁ g₂ := by
    ext
    · rw [SemidirectProduct.mul_left, mul_rad, ofAdd_add, mulAutMultiplicativeHom_apply,
        toAdd_ofAdd]
    · rfl

variable (H V) in
/-- Definitional unfolding of `AffineSemidirectGroup.equivSemidirectProduct`. -/
lemma equivSemidirectProduct_def :
    equivSemidirectProduct H V =
      { toFun := fun g ↦ ⟨Multiplicative.ofAdd g.rad, g.levi⟩
        invFun := fun p ↦ ⟨p.right, Multiplicative.toAdd p.left⟩
        left_inv := fun g ↦ by ext <;> rfl
        right_inv := fun p ↦ by ext <;> rfl
        map_mul' := fun g₁ g₂ ↦ by
          ext
          · rw [SemidirectProduct.mul_left, mul_rad, ofAdd_add, mulAutMultiplicativeHom_apply,
              toAdd_ofAdd]
          · rfl } :=
  rfl

/-- Evaluation of `AffineSemidirectGroup.equivSemidirectProduct`. -/
@[simp, grind =]
lemma equivSemidirectProduct_apply (g : AffineSemidirectGroup H V) :
    equivSemidirectProduct H V g = ⟨Multiplicative.ofAdd g.rad, g.levi⟩ :=
  rfl

/-- Evaluation of the inverse of `AffineSemidirectGroup.equivSemidirectProduct`. -/
@[simp, grind =]
lemma equivSemidirectProduct_symm_apply (p : Multiplicative V ⋊[mulAutMultiplicativeHom H V] H) :
    (equivSemidirectProduct H V).symm p = ⟨p.right, Multiplicative.toAdd p.left⟩ :=
  rfl

/-- Concrete non-commutativity witness for the dihedral-type semidirect product
$\mathbb{Z}^\times \ltimes \mathbb{Z}$: $(-1, 0)$ and $(1, 1)$ do not commute. -/
theorem not_commute_intUnits_int :
    ¬ Commute (⟨-1, 0⟩ : AffineSemidirectGroup ℤˣ ℤ) ⟨1, 1⟩ := by
  intro hcomm
  have hrad := congr_arg AffineSemidirectGroup.rad hcomm.eq
  simp [Units.smul_def] at hrad

/-- Concrete non-bot witness for the Levi subgroup
$L_0(\mathbb{Z}^\times, \mathbb{Z}) \le \mathbb{Z}^\times \ltimes \mathbb{Z}$ of
`AffineSemidirectGroup`. -/
theorem leviSubgroup_intUnits_int_ne_bot :
    leviSubgroup ℤˣ ℤ ≠ ⊥ := by
  have : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  exact leviSubgroup_ne_bot

end AffineSemidirectGroup

/-- Non-vacuity witness for `IsOneParameterSubgroup` via an injective homomorphism from
$\mathbb{Z}$ into the non-abelian semidirect product $\mathbb{Z}^\times \ltimes \mathbb{Z}$. -/
theorem exists_isOneParameterSubgroup :
    ∃ (k G : Type) (_ : AddGroup k) (_ : Group G) (_ : Nontrivial k) (_ : Nontrivial G)
      (u : k → G), Function.Injective u ∧ IsOneParameterSubgroup u :=
  ⟨ℤ, AffineSemidirectGroup ℤˣ ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    AffineSemidirectGroup.unipotentInclusion,
    AffineSemidirectGroup.injective_unipotentInclusion,
    AffineSemidirectGroup.isOneParameterSubgroup_unipotentInclusion⟩

/-- Non-vacuity witness for `IsGeneratedByUnipotentOneParameterSubgroups` on the non-bot unipotent
radical of the non-abelian group $\mathbb{Z}^\times \ltimes \mathbb{Z}$. -/
theorem exists_isGeneratedByUnipotentOneParameterSubgroups :
    ∃ (k G : Type) (_ : AddGroup k) (_ : Group G) (_ : Nontrivial k) (_ : Nontrivial G)
      (𝒰 : Set (k → G)) (H : Subgroup G),
      H ≠ ⊥ ∧ IsGeneratedByUnipotentOneParameterSubgroups 𝒰 H :=
  ⟨ℤ, AffineSemidirectGroup ℤˣ ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    {AffineSemidirectGroup.unipotentInclusion},
    AffineSemidirectGroup.unipotentSubgroup ℤˣ ℤ,
    AffineSemidirectGroup.unipotentSubgroup_ne_bot,
    AffineSemidirectGroup.unipotentSubgroup_isGeneratedByUnipotent⟩

/-- Non-vacuity witness for `LeviDecomposition` on the non-abelian semidirect product
$\mathbb{Z}^\times \ltimes \mathbb{Z}$ with non-bot Levi and unipotent subgroups. -/
theorem exists_leviDecomposition :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (L U : Subgroup G),
      (∃ x y : G, ¬ Commute x y) ∧ L ≠ ⊥ ∧ U ≠ ⊥ ∧ LeviDecomposition L U :=
  ⟨AffineSemidirectGroup ℤˣ ℤ, inferInstance, inferInstance,
    AffineSemidirectGroup.leviSubgroup ℤˣ ℤ, AffineSemidirectGroup.unipotentSubgroup ℤˣ ℤ,
    ⟨⟨-1, 0⟩, ⟨1, 1⟩, AffineSemidirectGroup.not_commute_intUnits_int⟩,
    AffineSemidirectGroup.leviSubgroup_intUnits_int_ne_bot,
    AffineSemidirectGroup.unipotentSubgroup_ne_bot, AffineSemidirectGroup.leviDecomposition⟩

end AffineSemidirectProduct
