module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Combinatorics.Hall.Basic
import TauCeti.GroupTheory.Coset.Basic

/-!
# Two-Sided Transversals, Common Coset Representatives, and Double-Coset Degree Criteria

For subgroups $H, K \le G$ of an arbitrary group $G$, this module formalizes two-sided transversals
`Subgroup.IsTwoSidedTransversal` and common left transversals `Subgroup.IsCommonLeftTransversal`
(with additive counterparts in `AddSubgroup`), establishes their inversion and normality laws,
proves Ore's complete bipartite coset incidence inside each double coset $H a K$ with explicit
left/right coset fiber bijections, proves Ore's unconditional double-coset degree criterion and
pointed upgrade ($1 \in S$), establishes the Miller–Hall theorems for subgroups of equal finite
index in arbitrary groups, and exhibits `[Nontrivial]` witnesses on $S_3$ and $\mathbb{Q} \rtimes
\mathbb{Q}^\times$.

## Main declarations

- `Subgroup.IsTwoSidedTransversal`, `AddSubgroup.IsTwoSidedTransversal`,
  `Subgroup.IsCommonLeftTransversal`, `AddSubgroup.IsCommonLeftTransversal`: two-sided and common
  left coset transversal predicates with inversion, normality, and subgroup-complement laws.
- `Subgroup.leftCoset_inter_rightCoset_nonempty_of_mem_doubleCoset`,
  `Subgroup.doubleCosetLeftCosetEquiv`, `Subgroup.doubleCosetRightCosetEquiv`: complete bipartite
  coset incidence and explicit left/right coset fiber bijections inside $H a K$.
- `Subgroup.exists_isComplement_left_right_iff`, `Subgroup.exists_isTwoSidedTransversal_iff`,
  `Subgroup.IsTwoSidedTransversal.exists_one_mem`: Ore's unconditional double-coset degree
  criterion and pointed upgrade ($1 \in S$).
- `Subgroup.IsCommonLeftTransversal.index_eq`, `Subgroup.relIndex_map_conj_eq_of_index_eq`,
  `Subgroup.exists_left_right_transversal_of_index_eq`, `Subgroup.exists_isTwoSidedTransversal`,
  `Subgroup.exists_isCommonLeftTransversal_of_index_eq`,
  `Subgroup.exists_isCommonLeftTransversal_iff_index_eq`: Miller–Hall finite-index theorems.
- `Subgroup.perm_fin_three_common_twoSided_transversal_witness`,
  `Subgroup.affine_rat_ore_infinite_index_sharpness_witness`: `[Nontrivial]` witnesses on $S_3$ and
  $\mathbb{Q} \rtimes \mathbb{Q}^\times$.
-/

public section

open scoped Pointwise

namespace Subgroup

section TwoSidedAndCommonTransversal

variable {G : Type*} [Group G] {H K : Subgroup G} {S T : Set G}

/-- A subset $S \subseteq G$ is a two-sided transversal of $H \le G$ if $S$ is both a left
transversal (`Subgroup.IsComplement S H`) and a right transversal (`Subgroup.IsComplement H S`). -/
@[to_additive /-- A subset $S \subseteq G$ is a two-sided transversal of $H \le G$ if $S$ is both
a left transversal and a right transversal of $H$. -/]
def IsTwoSidedTransversal (H : Subgroup G) (S : Set G) : Prop := IsComplement S H ∧ IsComplement H S

/-- Simultaneous left and right complement characterization of `Subgroup.IsTwoSidedTransversal`. -/
@[to_additive (attr := simp, grind =)] theorem isTwoSidedTransversal_iff :
    H.IsTwoSidedTransversal S ↔ IsComplement S H ∧ IsComplement H S := (Iff.rfl)

/-- A two-sided transversal of $H$ is a left transversal of $H$. -/
@[to_additive] theorem IsTwoSidedTransversal.isComplement_left (h : H.IsTwoSidedTransversal S) :
    IsComplement S H := h.1

/-- A two-sided transversal of $H$ is a right transversal of $H$. -/
@[to_additive] theorem IsTwoSidedTransversal.isComplement_right (h : H.IsTwoSidedTransversal S) :
    IsComplement H S := h.2

/-- A subset $S \subseteq G$ is a common left transversal of $H, K \le G$ if $S$ is a left
transversal of both $H$ and $K$. -/
@[to_additive /-- A subset $S \subseteq G$ is a common left transversal of $H, K \le G$ if $S$ is
a left transversal of both $H$ and $K$. -/]
def IsCommonLeftTransversal (H K : Subgroup G) (S : Set G) : Prop :=
  IsComplement S H ∧ IsComplement S K

/-- Simultaneous left-complement characterization of `Subgroup.IsCommonLeftTransversal`. -/
@[to_additive (attr := simp, grind =)] theorem isCommonLeftTransversal_iff :
    IsCommonLeftTransversal H K S ↔ IsComplement S H ∧ IsComplement S K := (Iff.rfl)

/-- First projection from `Subgroup.IsCommonLeftTransversal`. -/
@[to_additive]
theorem IsCommonLeftTransversal.isComplement_left (h : IsCommonLeftTransversal H K S) :
    IsComplement S H := h.1

/-- Second projection from `Subgroup.IsCommonLeftTransversal`. -/
@[to_additive]
theorem IsCommonLeftTransversal.isComplement_right (h : IsCommonLeftTransversal H K S) :
    IsComplement S K := h.2

/-- Symmetry of `Subgroup.IsCommonLeftTransversal` in the two subgroups. -/
@[to_additive] theorem IsCommonLeftTransversal.symm (h : IsCommonLeftTransversal H K S) :
    IsCommonLeftTransversal K H S := ⟨h.2, h.1⟩

/-- `Subgroup.IsCommonLeftTransversal H K S` is symmetric in $H$ and $K$. -/
@[to_additive] theorem isCommonLeftTransversal_comm :
    IsCommonLeftTransversal H K S ↔ IsCommonLeftTransversal K H S :=
  ⟨IsCommonLeftTransversal.symm, IsCommonLeftTransversal.symm⟩

/-- Every left transversal of $H$ is a common left transversal of $H$ with itself. -/
@[to_additive]
theorem IsCommonLeftTransversal.refl (h : IsComplement S H) : IsCommonLeftTransversal H H S :=
  ⟨h, h⟩

/-- $S$ is a common left transversal of $H$ and $H$ iff $S$ is a left transversal of $H$. -/
@[to_additive] theorem isCommonLeftTransversal_self :
    IsCommonLeftTransversal H H S ↔ IsComplement S H := and_self_iff

/-- Pointwise inversion exchanges the factors of `Subgroup.IsComplement`. -/
@[to_additive] theorem isComplement_inv_inv : IsComplement S⁻¹ T⁻¹ ↔ IsComplement T S := by
  have aux : ∀ {A B : Set G}, IsComplement A B → IsComplement B⁻¹ A⁻¹ := fun {A B} hAB ↦ by
    let ϕ : A × B ≃ ↥(B⁻¹) × ↥(A⁻¹) :=
      { toFun := fun y ↦ (⟨y.2.val⁻¹, Set.inv_mem_inv.mpr y.2.property⟩,
          ⟨y.1.val⁻¹, Set.inv_mem_inv.mpr y.1.property⟩)
        invFun := fun x ↦ (⟨x.2.val⁻¹, Set.mem_inv.mp x.2.property⟩, ⟨x.1.val⁻¹,
          Set.mem_inv.mp x.1.property⟩)
        left_inv := fun _ ↦ Prod.ext (Subtype.ext (inv_inv _)) (Subtype.ext (inv_inv _))
        right_inv := fun _ ↦ Prod.ext (Subtype.ext (inv_inv _)) (Subtype.ext (inv_inv _)) }
    let ψ : G ≃ G := Equiv.inv G; have hf : (ψ ∘ fun y : A × B ↦ y.1.val * y.2.val) =
        (fun x : ↥(B⁻¹) × ↥(A⁻¹) ↦ x.1.val * x.2.val) ∘ ϕ := by ext ⟨a, b⟩; simp [ϕ, ψ, mul_inv_rev]
    have hbij : Function.Bijective ((fun x : ↥(B⁻¹) × ↥(A⁻¹) ↦ x.1.val * x.2.val) ∘ ϕ) := by
      rw [← hf, ψ.comp_bijective]; exact hAB
    exact (Equiv.bijective_comp ϕ _).mp hbij
  exact ⟨fun h ↦ by simpa only [inv_inv] using aux h, aux⟩

/-- Pointwise inversion exchanges left transversals of $H$ with right transversals of $H$. -/
@[to_additive]
theorem isComplement_inv_left : IsComplement S⁻¹ (H : Set G) ↔ IsComplement (H : Set G) S := by
  have hH : (H : Set G)⁻¹ = (H : Set G) := Set.ext fun _ ↦ inv_mem_iff
  rw [← isComplement_inv_inv, hH, inv_inv]

/-- Pointwise inversion exchanges right transversals of $H$ with left transversals of $H$. -/
@[to_additive]
theorem isComplement_inv_right : IsComplement (H : Set G) S⁻¹ ↔ IsComplement S (H : Set G) := by
  rw [← isComplement_inv_left, inv_inv]

/-- Pointwise inversion preserves two-sided transversals of $H \le G$. -/
@[to_additive] theorem isTwoSidedTransversal_inv_iff :
    H.IsTwoSidedTransversal S⁻¹ ↔ H.IsTwoSidedTransversal S := by
  rw [isTwoSidedTransversal_iff, isTwoSidedTransversal_iff, isComplement_inv_left,
    isComplement_inv_right, and_comm]

/-- If $S$ is a two-sided transversal of $H$, then $S^{-1}$ is a two-sided transversal of $H$. -/
@[to_additive]
theorem IsTwoSidedTransversal.inv (h : H.IsTwoSidedTransversal S) : H.IsTwoSidedTransversal S⁻¹ :=
  isTwoSidedTransversal_inv_iff.mpr h

/-- When $H \trianglelefteq G$ is normal, left and right transversals of $H$ coincide. -/
@[to_additive] theorem isComplement_comm_of_normal [hN : H.Normal] :
    IsComplement S (H : Set G) ↔ IsComplement (H : Set G) S := by
  rw [isComplement_iff_existsUnique_inv_mul_mem, isComplement_iff_existsUnique_mul_inv_mem]
  exact forall_congr' fun _ ↦ existsUnique_congr fun _ ↦ hN.mem_comm_iff

/-- When $H \trianglelefteq G$ is normal, two-sided and left transversals of $H$ coincide. -/
@[to_additive] theorem isTwoSidedTransversal_iff_isComplement_left [H.Normal] :
    H.IsTwoSidedTransversal S ↔ IsComplement S (H : Set G) := by
  rw [isTwoSidedTransversal_iff, ← isComplement_comm_of_normal, and_self_iff]

/-- When $H \trianglelefteq G$ is normal, two-sided and right transversals of $H$ coincide. -/
@[to_additive] theorem isTwoSidedTransversal_iff_isComplement_right [H.Normal] :
    H.IsTwoSidedTransversal S ↔ IsComplement (H : Set G) S := by
  rw [isTwoSidedTransversal_iff, isComplement_comm_of_normal, and_self_iff]

/-- `Set.univ` is a two-sided transversal of the trivial subgroup $\bot$. -/
@[to_additive]
theorem isTwoSidedTransversal_bot_univ : (⊥ : Subgroup G).IsTwoSidedTransversal Set.univ := by
  rw [isTwoSidedTransversal_iff, coe_bot]
  exact ⟨isComplement_univ_singleton, isComplement_singleton_univ⟩

/-- A subset $S \subseteq G$ is a two-sided transversal of $\bot$ iff $S = \mathrm{univ}$. -/
@[to_additive]
theorem isTwoSidedTransversal_bot_iff :
    (⊥ : Subgroup G).IsTwoSidedTransversal S ↔ S = Set.univ := by
  rw [isTwoSidedTransversal_iff, coe_bot, isComplement_singleton_right, isComplement_singleton_left,
    and_self_iff]

/-- Every singleton $\{g\}$ is a two-sided transversal of the improper subgroup $\top$. -/
@[to_additive]
theorem isTwoSidedTransversal_top_singleton (g : G) :
    (⊤ : Subgroup G).IsTwoSidedTransversal {g} := by
  rw [isTwoSidedTransversal_iff, coe_top]
  exact ⟨isComplement_singleton_univ, isComplement_univ_singleton⟩

/-- A subset $S \subseteq G$ is a two-sided transversal of $\top$ iff $S$ is a singleton. -/
@[to_additive] theorem isTwoSidedTransversal_top_iff :
    (⊤ : Subgroup G).IsTwoSidedTransversal S ↔ ∃ g : G, S = {g} := by
  rw [isTwoSidedTransversal_iff, coe_top, isComplement_univ_right, isComplement_univ_left,
    and_self_iff]

/-- Every complementary subgroup $K \le G$ (`K.IsComplement' H`) is a two-sided transversal. -/
@[to_additive]
theorem IsComplement'.isTwoSidedTransversal (h : K.IsComplement' H) : H.IsTwoSidedTransversal K :=
  ⟨h, h.symm⟩

end TwoSidedAndCommonTransversal

section DoubleCosetBipartite

variable {G : Type*} [Group G] {H K : Subgroup G} {a x y : G}

/-- For $x \in H a K$, the left coset $x K$ is contained in $H a K$. -/
theorem leftCoset_subset_doubleCoset (hx : x ∈ DoubleCoset.doubleCoset a (H : Set G) K) :
    x • (K : Set G) ⊆ DoubleCoset.doubleCoset a (H : Set G) K := by
  obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  rintro _ ⟨k', hk', rfl⟩
  exact DoubleCoset.mem_doubleCoset.mpr ⟨h, hh, k * k', K.mul_mem hk hk', by simp [mul_assoc]⟩

/-- A left coset $x K$ is contained in $H a K$ if and only if $x \in H a K$. -/
@[simp, grind =] theorem leftCoset_subset_doubleCoset_iff :
    x • (K : Set G) ⊆ DoubleCoset.doubleCoset a (H : Set G) K ↔
      x ∈ DoubleCoset.doubleCoset a (H : Set G) K :=
  ⟨fun h ↦ h ⟨1, K.one_mem, mul_one x⟩, leftCoset_subset_doubleCoset⟩

/-- For $y \in H a K$, the right coset $H y$ is contained in $H a K$. -/
theorem rightCoset_subset_doubleCoset (hy : y ∈ DoubleCoset.doubleCoset a (H : Set G) K) :
    MulOpposite.op y • (H : Set G) ⊆ DoubleCoset.doubleCoset a (H : Set G) K := by
  obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  rintro _ ⟨h', hh', rfl⟩
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨h' * h, H.mul_mem hh' hh, k, hk, by simp [MulOpposite.smul_eq_mul_unop, mul_assoc]⟩

/-- A right coset $H y$ is contained in $H a K$ if and only if $y \in H a K$. -/
@[simp, grind =] theorem rightCoset_subset_doubleCoset_iff :
    MulOpposite.op y • (H : Set G) ⊆ DoubleCoset.doubleCoset a (H : Set G) K ↔
      y ∈ DoubleCoset.doubleCoset a (H : Set G) K :=
  ⟨fun h ↦ h ⟨1, H.one_mem, one_mul y⟩, rightCoset_subset_doubleCoset⟩

/-- Complete bipartite coset incidence inside a double coset: for all $x, y \in H a K$, the left
coset $x K$ and the right coset $H y$ have nonempty intersection. -/
theorem leftCoset_inter_rightCoset_nonempty_of_mem_doubleCoset
    (hx : x ∈ DoubleCoset.doubleCoset a (H : Set G) K)
    (hy : y ∈ DoubleCoset.doubleCoset a (H : Set G) K) :
    ((x • (K : Set G)) ∩ (MulOpposite.op y • (H : Set G))).Nonempty := by
  obtain ⟨h₁, hh₁, k₁, hk₁, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  obtain ⟨h₂, hh₂, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  refine ⟨h₁ * a * k₂, ?_, ?_⟩
  · rw [mem_leftCoset_iff]
    have heq : (h₁ * a * k₁)⁻¹ * (h₁ * a * k₂) = k₁⁻¹ * k₂ := by simp [mul_assoc]
    exact heq ▸ K.mul_mem (K.inv_mem hk₁) hk₂
  · rw [mem_rightCoset_iff]
    have heq : h₁ * a * k₂ * (h₂ * a * k₂)⁻¹ = h₁ * h₂⁻¹ := by simp [mul_assoc]
    exact heq ▸ H.mul_mem hh₁ (H.inv_mem hh₂)

private lemma mem_inf_map_conj_subgroupOf_iff {h : H} :
    h ∈ (H ⊓ K.map (MulAut.conj a : G →* G)).subgroupOf H ↔ a⁻¹ * (h : G) * a ∈ K := by
  rw [mem_subgroupOf, mem_inf, and_iff_right h.property, mem_map]
  refine ⟨?_, fun hk ↦ ⟨a⁻¹ * (h : G) * a, hk, by simp [MulAut.conj_apply, ← mul_assoc]⟩⟩
  rintro ⟨k, hk, hka⟩
  have heq : a⁻¹ * (h : G) * a = k := by rw [← hka]; simp [MulAut.conj_apply, ← mul_assoc]
  rwa [heq]

private lemma preimage_quotientMk_eq_leftCoset (K : Subgroup G) (g : G) :
    ((↑) : G → G ⧸ K) ⁻¹' {(g : G ⧸ K)} = g • (K : Set G) :=
  QuotientGroup.eq_class_eq_leftCoset K g

private lemma preimage_rightRelMk_eq_rightCoset (H : Subgroup G) (g : G) :
    (Quotient.mk'' : G → Quotient (QuotientGroup.rightRel H)) ⁻¹' {Quotient.mk'' g} =
      MulOpposite.op g • (H : Set G) := by
  ext z
  rw [Set.mem_preimage, Set.mem_singleton_iff, Quotient.eq'', QuotientGroup.rightRel_apply,
    mem_rightCoset_iff]
  exact ⟨fun h ↦ by simpa using H.inv_mem h, fun h ↦ by simpa using H.inv_mem h⟩

private def doubleCosetLeftCosetFun (H K : Subgroup G) (a : G)
    (u : H ⧸ (H ⊓ K.map (MulAut.conj a : G →* G)).subgroupOf H) :
    {q : G ⧸ K // ((↑) : G → G ⧸ K) ⁻¹' {q} ⊆ DoubleCoset.doubleCoset a (H : Set G) K} :=
  Quotient.liftOn' u
    (fun h : H ↦ ⟨(((h : G) * a : G) : G ⧸ K), by
      rw [preimage_quotientMk_eq_leftCoset, leftCoset_subset_doubleCoset_iff]
      exact DoubleCoset.mem_doubleCoset.mpr ⟨h, h.property, 1, K.one_mem, by simp⟩⟩)
    fun h₁ h₂ hh ↦ Subtype.ext <| QuotientGroup.eq.mpr <| by
      have hm := mem_inf_map_conj_subgroupOf_iff.mp (QuotientGroup.leftRel_apply.mp hh)
      simpa [mul_assoc] using hm

private lemma doubleCosetLeftCosetFun_bijective (H K : Subgroup G) (a : G) :
    Function.Bijective (doubleCosetLeftCosetFun H K a) := by
  refine ⟨fun u₁ u₂ heq ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · induction u₁ using QuotientGroup.induction_on with | H h₁ =>
    induction u₂ using QuotientGroup.induction_on with | H h₂ =>
    have hq : (((h₁ : G) * a : G) : G ⧸ K) = (((h₂ : G) * a : G) : G ⧸ K) :=
      congrArg Subtype.val heq
    rw [QuotientGroup.eq] at hq ⊢
    exact mem_inf_map_conj_subgroupOf_iff.mpr (by simpa [mul_assoc] using hq)
  · induction q using QuotientGroup.induction_on with | H x =>
    obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp (hq rfl)
    exact ⟨((⟨h, hh⟩ : H) : H ⧸ (H ⊓ K.map (MulAut.conj a : G →* G)).subgroupOf H),
      Subtype.ext (QuotientGroup.eq.mpr (by simpa [mul_assoc] using hk))⟩

/-- Explicit bijection $H / (H \cap a K a^{-1}) \simeq \{q \in G / K \mid q \subseteq H a K\}$
sending $h (H \cap a K a^{-1}) \mapsto (h a) K$. -/
noncomputable def doubleCosetLeftCosetEquiv (H K : Subgroup G) (a : G) :
    H ⧸ (H ⊓ K.map (MulAut.conj a : G →* G)).subgroupOf H ≃
      {q : G ⧸ K // ((↑) : G → G ⧸ K) ⁻¹' {q} ⊆ DoubleCoset.doubleCoset a (H : Set G) K} :=
  Equiv.ofBijective (doubleCosetLeftCosetFun H K a) (doubleCosetLeftCosetFun_bijective H K a)

/-- Underlying left coset in $G / K$ of `Subgroup.doubleCosetLeftCosetEquiv` at $h \in H$. -/
@[simp, grind =] theorem coe_doubleCosetLeftCosetEquiv_mk (H K : Subgroup G) (a : G) (h : H) :
    (doubleCosetLeftCosetEquiv H K a
      (h : H ⧸ (H ⊓ K.map (MulAut.conj a : G →* G)).subgroupOf H) : G ⧸ K) =
      (((h : G) * a : G) : G ⧸ K) := (rfl)

/-- Pointwise specification of `Subgroup.doubleCosetLeftCosetEquiv` via `u.out`. -/
theorem doubleCosetLeftCosetEquiv_def (H K : Subgroup G) (a : G)
    (u : H ⧸ (H ⊓ K.map (MulAut.conj a : G →* G)).subgroupOf H) :
    (doubleCosetLeftCosetEquiv H K a u : G ⧸ K) = (((u.out : G) * a : G) : G ⧸ K) := by
  conv_lhs => rw [← QuotientGroup.out_eq' u]
  rfl

/-- Subtype evaluation of `Subgroup.doubleCosetLeftCosetEquiv` on the class of $h \in H$. -/
theorem doubleCosetLeftCosetEquiv_mk (H K : Subgroup G) (a : G) (h : H) :
    doubleCosetLeftCosetEquiv H K a
      (h : H ⧸ (H ⊓ K.map (MulAut.conj a : G →* G)).subgroupOf H) =
      ⟨(((h : G) * a : G) : G ⧸ K), fun _ hz ↦ leftCoset_subset_doubleCoset
        (DoubleCoset.mem_doubleCoset.mpr ⟨(h : G), h.property, 1, K.one_mem, by simp⟩)
        ((mem_leftCoset_iff ((h : G) * a)).mpr (QuotientGroup.eq.mp hz.symm))⟩ :=
  Subtype.ext (coe_doubleCosetLeftCosetEquiv_mk H K a h)

/-- Inverse evaluation of `Subgroup.doubleCosetLeftCosetEquiv` on $(h a) K$. -/
@[simp] theorem doubleCosetLeftCosetEquiv_symm_mk (H K : Subgroup G) (a : G) (h : H)
    (hsub : ((↑) : G → G ⧸ K) ⁻¹' {(((h : G) * a : G) : G ⧸ K)} ⊆
      DoubleCoset.doubleCoset a (H : Set G) K) :
    (doubleCosetLeftCosetEquiv H K a).symm ⟨(((h : G) * a : G) : G ⧸ K), hsub⟩ =
      (h : H ⧸ (H ⊓ K.map (MulAut.conj a : G →* G)).subgroupOf H) :=
  (doubleCosetLeftCosetEquiv H K a).symm_apply_apply
    (h : H ⧸ (H ⊓ K.map (MulAut.conj a : G →* G)).subgroupOf H)

private def doubleCosetRightCosetFun (H K : Subgroup G) (a : G)
    (v : K ⧸ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K) :
    {r : Quotient (QuotientGroup.rightRel H) //
      Quotient.mk'' ⁻¹' {r} ⊆ DoubleCoset.doubleCoset a (H : Set G) K} :=
  Quotient.liftOn' v
    (fun k : K ↦ ⟨Quotient.mk'' (a * (k : G)⁻¹), by
      rw [preimage_rightRelMk_eq_rightCoset, rightCoset_subset_doubleCoset_iff]
      exact DoubleCoset.mem_doubleCoset.mpr ⟨1, H.one_mem, (k : G)⁻¹, K.inv_mem k.property,
        by simp⟩⟩)
    fun k₁ k₂ hk ↦ Subtype.ext <| Quotient.sound' <| by
      rw [QuotientGroup.rightRel_apply]
      have hk' : k₂⁻¹ * k₁ ∈ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K := by
        simpa using Subgroup.inv_mem _ (QuotientGroup.leftRel_apply.mp hk)
      have hm := mem_inf_map_conj_subgroupOf_iff.mp hk'; simpa [mul_assoc] using hm

private lemma doubleCosetRightCosetFun_bijective (H K : Subgroup G) (a : G) :
    Function.Bijective (doubleCosetRightCosetFun H K a) := by
  refine ⟨fun v₁ v₂ heq ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · induction v₁ using QuotientGroup.induction_on with | H k₁ =>
    induction v₂ using QuotientGroup.induction_on with | H k₂ =>
    have hr : (Quotient.mk'' (a * (k₁ : G)⁻¹) : Quotient (QuotientGroup.rightRel H)) =
        Quotient.mk'' (a * (k₂ : G)⁻¹) := congrArg Subtype.val heq
    rw [Quotient.eq'', QuotientGroup.rightRel_apply] at hr; rw [QuotientGroup.eq]
    have hm : k₂⁻¹ * k₁ ∈ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K :=
      mem_inf_map_conj_subgroupOf_iff.mpr (by simpa [mul_assoc] using hr)
    simpa using Subgroup.inv_mem _ hm
  · induction r using Quotient.inductionOn with | h y =>
    obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp (hr rfl)
    refine ⟨(((⟨k, hk⟩ : K)⁻¹ : K) :
        K ⧸ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K),
      Subtype.ext (Quotient.sound' ?_)⟩
    rw [QuotientGroup.rightRel_apply]; simpa [mul_assoc] using hh

/-- Explicit bijection $K / (K \cap a^{-1} H a) \simeq \{r \in H \backslash G \mid r \subseteq
H a K\}$ sending $k (K \cap a^{-1} H a) \mapsto H (a k^{-1})$. -/
noncomputable def doubleCosetRightCosetEquiv (H K : Subgroup G) (a : G) :
    K ⧸ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K ≃
      {r : Quotient (QuotientGroup.rightRel H) //
        Quotient.mk'' ⁻¹' {r} ⊆ DoubleCoset.doubleCoset a (H : Set G) K} :=
  Equiv.ofBijective (doubleCosetRightCosetFun H K a) (doubleCosetRightCosetFun_bijective H K a)

/-- Underlying right coset of `Subgroup.doubleCosetRightCosetEquiv` at $k \in K$. -/
@[simp, grind =] theorem coe_doubleCosetRightCosetEquiv_mk (H K : Subgroup G) (a : G) (k : K) :
    (doubleCosetRightCosetEquiv H K a
      (k : K ⧸ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K) :
        Quotient (QuotientGroup.rightRel H)) =
      Quotient.mk'' (a * (k : G)⁻¹) := (rfl)

/-- Pointwise specification of `Subgroup.doubleCosetRightCosetEquiv` via `v.out`. -/
theorem doubleCosetRightCosetEquiv_def (H K : Subgroup G) (a : G)
    (v : K ⧸ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K) :
    (doubleCosetRightCosetEquiv H K a v : Quotient (QuotientGroup.rightRel H)) =
      Quotient.mk'' (a * (v.out : G)⁻¹) := by
  conv_lhs => rw [← QuotientGroup.out_eq' v]
  rfl

/-- Subtype evaluation of `Subgroup.doubleCosetRightCosetEquiv` on the class of $k \in K$. -/
theorem doubleCosetRightCosetEquiv_mk (H K : Subgroup G) (a : G) (k : K) :
    doubleCosetRightCosetEquiv H K a
      (k : K ⧸ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K) =
      ⟨Quotient.mk'' (a * (k : G)⁻¹), fun _ hz ↦ rightCoset_subset_doubleCoset
        (DoubleCoset.mem_doubleCoset.mpr ⟨1, H.one_mem, (k : G)⁻¹, K.inv_mem k.property, by simp⟩)
        ((mem_rightCoset_iff (a * (k : G)⁻¹)).mpr
          (by simpa using H.inv_mem (QuotientGroup.rightRel_apply.mp (Quotient.exact' hz))))⟩ :=
  Subtype.ext (coe_doubleCosetRightCosetEquiv_mk H K a k)

/-- Inverse evaluation of `Subgroup.doubleCosetRightCosetEquiv` on $H (a k^{-1})$. -/
@[simp] theorem doubleCosetRightCosetEquiv_symm_mk (H K : Subgroup G) (a : G) (k : K)
    (hsub : Quotient.mk'' ⁻¹'
      {(Quotient.mk'' (a * (k : G)⁻¹) : Quotient (QuotientGroup.rightRel H))} ⊆
      DoubleCoset.doubleCoset a (H : Set G) K) :
    (doubleCosetRightCosetEquiv H K a).symm ⟨Quotient.mk'' (a * (k : G)⁻¹), hsub⟩ =
      (k : K ⧸ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K) :=
  (doubleCosetRightCosetEquiv H K a).symm_apply_apply
    (k : K ⧸ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K)

end DoubleCosetBipartite

section OreCriterion

variable {G : Type*} [Group G] {H : Subgroup G} {S : Set G}

/-- Ore's unconditional double-coset degree criterion: arbitrary subgroups $H, K \le G$ admit a
subset $S \subseteq G$ that is simultaneously a left transversal of $K$ and a right transversal of
$H$ if and only if for every $a \in G$ there exists a bijection between
$H / (H \cap a K a^{-1})$ and $K / (K \cap a^{-1} H a)$. -/
theorem exists_isComplement_left_right_iff (H K : Subgroup G) :
    (∃ S : Set G, IsComplement S (K : Set G) ∧ IsComplement (H : Set G) S) ↔
      ∀ a : G, Nonempty
        (H ⧸ (H ⊓ K.map (MulAut.conj a : G →* G)).subgroupOf H ≃
          K ⧸ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hSK, hHS⟩ a
    let eSL : {q : G ⧸ K // ((↑) : G → G ⧸ K) ⁻¹' {q} ⊆ DoubleCoset.doubleCoset a (H : Set G) K} ≃
        {s : S // (s : G) ∈ DoubleCoset.doubleCoset a (H : Set G) K} :=
      hSK.leftQuotientEquiv.subtypeEquiv fun q ↦ by
        have hmk : (((hSK.leftQuotientEquiv q : S) : G) : G ⧸ K) = q :=
          hSK.quotientGroupMk_leftQuotientEquiv q
        conv_lhs => rw [← hmk]
        rw [preimage_quotientMk_eq_leftCoset, leftCoset_subset_doubleCoset_iff]
    let eSR : {r : Quotient (QuotientGroup.rightRel H) //
          Quotient.mk'' ⁻¹' {r} ⊆ DoubleCoset.doubleCoset a (H : Set G) K} ≃
        {s : S // (s : G) ∈ DoubleCoset.doubleCoset a (H : Set G) K} :=
      hHS.rightQuotientEquiv.subtypeEquiv fun r ↦ by
        conv_lhs => rw [← hHS.mk''_rightQuotientEquiv r]
        rw [preimage_rightRelMk_eq_rightCoset, rightCoset_subset_doubleCoset_iff]
    exact ⟨((doubleCosetLeftCosetEquiv H K a).trans eSL).trans
      (eSR.symm.trans (doubleCosetRightCosetEquiv H K a).symm)⟩
  · intro hall
    let DC := Quotient (DoubleCoset.setoid (H : Set G) K)
    let e (d : DC) := Classical.choice (hall d.out)
    let Idx := Σ d : DC, H ⧸ (H ⊓ K.map (MulAut.conj d.out : G →* G)).subgroupOf H
    let φ : Idx → G := fun p ↦ (p.2.out : G) * p.1.out * ((e p.1 p.2).out : G)⁻¹
    have hφ_mem : ∀ p : Idx, φ p ∈ DoubleCoset.doubleCoset p.1.out (H : Set G) K := fun p ↦
      DoubleCoset.mem_doubleCoset.mpr
        ⟨p.2.out, p.2.out.property, ((e p.1 p.2).out : G)⁻¹, K.inv_mem (e p.1 p.2).out.property,
          rfl⟩
    have hmk_mem : ∀ x : G, x ∈ DoubleCoset.doubleCoset (Quotient.mk'' x : DC).out (H : Set G) K :=
      fun x ↦ by
        have hd : DoubleCoset.doubleCoset x (H : Set G) K =
            DoubleCoset.doubleCoset (Quotient.mk'' x : DC).out (H : Set G) K :=
          Quotient.exact' (Quotient.out_eq' (Quotient.mk'' x : DC)).symm
        exact hd ▸ DoubleCoset.mem_doubleCoset_self H K x
    have hdc_eq : ∀ {d₁ d₂ : DC} {z : G}, z ∈ DoubleCoset.doubleCoset d₁.out (H : Set G) K →
        z ∈ DoubleCoset.doubleCoset d₂.out (H : Set G) K → d₁ = d₂ := fun {d₁ d₂ _} hz₁ hz₂ ↦ by
      rw [← Quotient.out_eq' d₁, ← Quotient.out_eq' d₂]
      exact Quotient.sound' ((DoubleCoset.doubleCoset_eq_of_mem hz₁).symm.trans
        (DoubleCoset.doubleCoset_eq_of_mem hz₂))
    have hφL : ∀ p : Idx, ((φ p : G) : G ⧸ K) =
        (doubleCosetLeftCosetEquiv H K p.1.out p.2 : G ⧸ K) := fun ⟨d, u⟩ ↦ by
      have h1 : ((φ ⟨d, u⟩ : G) : G ⧸ K) = (((u.out : G) * d.out : G) : G ⧸ K) :=
        QuotientGroup.eq.mpr (by simp [φ, mul_assoc])
      rw [h1, ← coe_doubleCosetLeftCosetEquiv_mk H K d.out u.out, QuotientGroup.out_eq']
    have hφR : ∀ p : Idx, (Quotient.mk'' (φ p) : Quotient (QuotientGroup.rightRel H)) =
        (doubleCosetRightCosetEquiv H K p.1.out (e p.1 p.2) :
          Quotient (QuotientGroup.rightRel H)) := fun ⟨d, u⟩ ↦ by
      have h1 : (Quotient.mk'' (φ ⟨d, u⟩) : Quotient (QuotientGroup.rightRel H)) =
          Quotient.mk'' (d.out * ((e d u).out : G)⁻¹) :=
        Quotient.sound' <| QuotientGroup.rightRel_apply.mpr <| by simp [φ, mul_assoc]
      rw [h1, ← coe_doubleCosetRightCosetEquiv_mk H K d.out (e d u).out, QuotientGroup.out_eq']
    have hbijL : Function.Bijective (fun p : Idx ↦ ((φ p : G) : G ⧸ K)) := by
      refine ⟨fun ⟨d₁, u₁⟩ ⟨d₂, u₂⟩ heq ↦ ?_, fun q ↦ ?_⟩
      · change ((φ ⟨d₁, u₁⟩ : G) : G ⧸ K) = ((φ ⟨d₂, u₂⟩ : G) : G ⧸ K) at heq
        have hd : d₁ = d₂ :=
          hdc_eq (hφ_mem ⟨d₁, u₁⟩) ((doubleCosetLeftCosetEquiv H K d₂.out u₂).property
          (by rw [Set.mem_preimage, Set.mem_singleton_iff, ← hφL ⟨d₂, u₂⟩, heq]))
        subst hd; rw [hφL, hφL] at heq
        exact congrArg (Sigma.mk d₁)
          ((doubleCosetLeftCosetEquiv H K d₁.out).injective (Subtype.ext heq))
      · let d : DC := Quotient.mk'' q.out
        have hsub : ((↑) : G → G ⧸ K) ⁻¹' {q} ⊆ DoubleCoset.doubleCoset d.out (H : Set G) K := by
          conv_lhs => rw [← QuotientGroup.out_eq' q]
          rw [preimage_quotientMk_eq_leftCoset, leftCoset_subset_doubleCoset_iff]
          exact hmk_mem q.out
        refine ⟨⟨d, (doubleCosetLeftCosetEquiv H K d.out).symm ⟨q, hsub⟩⟩, ?_⟩
        change ((φ ⟨d, _⟩ : G) : G ⧸ K) = q; rw [hφL]
        exact congrArg Subtype.val ((doubleCosetLeftCosetEquiv H K d.out).apply_symm_apply _)
    have hbijR : Function.Bijective
        (fun p : Idx ↦ (Quotient.mk'' (φ p) : Quotient (QuotientGroup.rightRel H))) := by
      refine ⟨fun ⟨d₁, u₁⟩ ⟨d₂, u₂⟩ heq ↦ ?_, fun r ↦ ?_⟩
      · change (Quotient.mk'' (φ ⟨d₁, u₁⟩) : Quotient (QuotientGroup.rightRel H)) =
          Quotient.mk'' (φ ⟨d₂, u₂⟩) at heq
        have hd : d₁ = d₂ := hdc_eq (hφ_mem ⟨d₁, u₁⟩)
          ((doubleCosetRightCosetEquiv H K d₂.out (e d₂ u₂)).property
            (by rw [Set.mem_preimage, Set.mem_singleton_iff, ← hφR ⟨d₂, u₂⟩, heq]))
        subst hd; rw [hφR, hφR] at heq
        exact congrArg (Sigma.mk d₁) ((e d₁).injective
          ((doubleCosetRightCosetEquiv H K d₁.out).injective (Subtype.ext heq)))
      · let d : DC := Quotient.mk'' r.out
        have hsub : Quotient.mk'' ⁻¹' {r} ⊆ DoubleCoset.doubleCoset d.out (H : Set G) K := by
          conv_lhs => rw [← Quotient.out_eq' r]
          rw [preimage_rightRelMk_eq_rightCoset, rightCoset_subset_doubleCoset_iff]
          exact hmk_mem r.out
        let v := (doubleCosetRightCosetEquiv H K d.out).symm ⟨r, hsub⟩
        refine ⟨⟨d, (e d).symm v⟩, ?_⟩
        change (Quotient.mk'' (φ ⟨d, (e d).symm v⟩) : Quotient (QuotientGroup.rightRel H)) = r
        rw [hφR, (e d).apply_symm_apply]
        exact congrArg Subtype.val ((doubleCosetRightCosetEquiv H K d.out).apply_symm_apply _)
    let eL := Equiv.ofBijective _ hbijL; let eR := Equiv.ofBijective _ hbijR
    exact ⟨Set.range φ,
      eL.symm.surjective.range_comp φ ▸ isComplement_range_left eL.apply_symm_apply,
      eR.symm.surjective.range_comp φ ▸ isComplement_range_right eR.apply_symm_apply⟩

/-- Ore's criterion for two-sided transversals: $H \le G$ admits a two-sided transversal in $G$ iff
for every $a \in G$ there exists a bijection $H / (H \cap a H a^{-1}) \simeq H / (H \cap a^{-1} H
a)$. -/
theorem exists_isTwoSidedTransversal_iff (H : Subgroup G) :
    (∃ S : Set G, H.IsTwoSidedTransversal S) ↔
      ∀ a : G, Nonempty
        (H ⧸ (H ⊓ H.map (MulAut.conj a : G →* G)).subgroupOf H ≃
          H ⧸ (H ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf H) := by
  simp_rw [isTwoSidedTransversal_iff]; exact exists_isComplement_left_right_iff H H

/-- Replacing the unique element $s_0 \in S \cap H$ of a left transversal $S$ of $H$ by $1$
produces a pointed left transversal of $H$. -/
@[to_additive]
theorem IsComplement.insert_one_diff_of_mem (hL : IsComplement S (H : Set G)) {s₀ : G}
    (hs₀S : s₀ ∈ S) (hs₀H : s₀ ∈ H) : IsComplement (insert (1 : G) (S \ {s₀})) (H : Set G) := by
  rw [isComplement_iff_existsUnique_inv_mul_mem]
  have hs₀_uniq : ∀ s : S, (s : G) ∈ H → (s : G) = s₀ := fun s hsH ↦
    congrArg Subtype.val <| (isComplement_iff_existsUnique_inv_mul_mem.mp hL 1).unique
      (y₁ := s) (y₂ := ⟨s₀, hs₀S⟩) (by simpa using H.inv_mem hsH) (by simpa using H.inv_mem hs₀H)
  intro g
  by_cases hg : g ∈ H
  · refine ⟨⟨1, Set.mem_insert 1 _⟩, by simpa using hg, ?_⟩
    rintro ⟨x, hx⟩ hxH; ext
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨hxS, hxne⟩
    · rfl
    · have hx_mem : x ∈ H := by simpa using H.inv_mem (H.mul_mem hxH (H.inv_mem hg))
      exact False.elim (hxne (hs₀_uniq ⟨x, hxS⟩ hx_mem))
  · obtain ⟨s, hsH, hs_uniq⟩ := isComplement_iff_existsUnique_inv_mul_mem.mp hL g
    have hs_ne : (s : G) ≠ s₀ := fun heq ↦ hg <| by
      have hm := H.mul_mem (heq.symm ▸ hs₀H) hsH; rwa [← mul_assoc, mul_inv_cancel, one_mul] at hm
    refine ⟨⟨s.val, Set.mem_insert_of_mem _ ⟨s.property, hs_ne⟩⟩, hsH, ?_⟩
    rintro ⟨x, hx⟩ hxH; ext
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨hxS, -⟩
    · exact False.elim (hg (by simpa using hxH))
    · exact congrArg (Subtype.val : S → G) (hs_uniq ⟨x, hxS⟩ hxH)

/-- Replacing the unique element $s_0 \in S \cap H$ of a two-sided transversal $S$ of $H$ by $1$
produces a pointed two-sided transversal of $H$. -/
@[to_additive]
theorem IsTwoSidedTransversal.insert_one_diff_of_mem (h : H.IsTwoSidedTransversal S) {s₀ : G}
    (hs₀S : s₀ ∈ S) (hs₀H : s₀ ∈ H) : H.IsTwoSidedTransversal (insert (1 : G) (S \ {s₀})) := by
  refine ⟨h.1.insert_one_diff_of_mem hs₀S hs₀H, ?_⟩
  rw [← isComplement_inv_left]
  have hinv : (insert (1 : G) (S \ {s₀}))⁻¹ = insert (1 : G) (S⁻¹ \ {s₀⁻¹}) := by
    ext x; simp [inv_eq_iff_eq_inv]
  rw [hinv]
  exact (isComplement_inv_left.mpr h.2).insert_one_diff_of_mem
    (Set.inv_mem_inv.mpr hs₀S) (H.inv_mem hs₀H)

/-- Pointed upgrade: if $H \le G$ admits a two-sided transversal, then $H$ admits a two-sided
transversal $S \subseteq G$ with $1 \in S$. -/
@[to_additive] theorem IsTwoSidedTransversal.exists_one_mem :
    (∃ S : Set G, H.IsTwoSidedTransversal S) →
      ∃ S : Set G, H.IsTwoSidedTransversal S ∧ (1 : G) ∈ S := by
  rintro ⟨S, hS⟩
  obtain ⟨s₀, hs₀H, -⟩ := isComplement_iff_existsUnique_inv_mul_mem.mp hS.1 1
  exact ⟨insert (1 : G) (S \ {(s₀ : G)}),
    hS.insert_one_diff_of_mem s₀.property (inv_mem_iff.mp (by simpa using hs₀H)),
      Set.mem_insert 1 _⟩

/-- A subgroup $H \le G$ admits a pointed two-sided transversal ($1 \in S$) iff it admits an
arbitrary two-sided transversal. -/
@[to_additive] theorem exists_isTwoSidedTransversal_and_one_mem_iff :
    (∃ S : Set G, H.IsTwoSidedTransversal S ∧ (1 : G) ∈ S) ↔
      ∃ S : Set G, H.IsTwoSidedTransversal S :=
  ⟨fun ⟨S, hS, _⟩ ↦ ⟨S, hS⟩, IsTwoSidedTransversal.exists_one_mem⟩

end OreCriterion

section MillerHall

variable {G : Type*} [Group G] {H K : Subgroup G} {S : Set G}

/-- If $H$ and $K$ admit a common left transversal $S \subseteq G$, then $[G : H] = [G : K]$. -/
@[to_additive]
theorem IsCommonLeftTransversal.index_eq (h : IsCommonLeftTransversal H K S) : H.index = K.index :=
  by rw [← h.1.card_left, ← h.2.card_left]

/-- If $S$ is both a left transversal of $K$ and a right transversal of $H$, then
$[G : H] = [G : K]$. -/
@[to_additive] theorem index_eq_of_isComplement_left_right (hSK : IsComplement S (K : Set G))
    (hHS : IsComplement (H : Set G) S) : H.index = K.index := by
  rw [← hHS.card_right, ← hSK.card_left]

/-- Equal finite-index double-coset degree identity: if $H, K \le G$ have equal finite index in an
arbitrary group $G$, then $[H : H \cap a K a^{-1}] = [K : K \cap a^{-1} H a]$ for all $a \in G$. -/
theorem relIndex_map_conj_eq_of_index_eq [H.FiniteIndex] [K.FiniteIndex]
    (h : H.index = K.index) (a : G) :
    (K.map (MulAut.conj a : G →* G)).relIndex H =
      (H.map (MulAut.conj a⁻¹ : G →* G)).relIndex K := by
  let N : Subgroup G := H.normalCore ⊓ K.normalCore; have hNnorm : N.Normal := inferInstance
  have hNH : N ≤ H := inf_le_left.trans H.normalCore_le
  have hNK : N ≤ K := inf_le_right.trans K.normalCore_le
  have hHN_KN : N.relIndex H = N.relIndex K :=
    mul_right_cancel₀ H.index_ne_zero (by rw [relIndex_mul_index hNH, h, relIndex_mul_index hNK])
  let L₁ : Subgroup G := H ⊓ K.map (MulAut.conj a : G →* G)
  let L₂ : Subgroup G := K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)
  have hNmap : ∀ g : G, N.map (MulAut.conj g : G →* G) = N := fun g ↦ by
    ext x; rw [mem_map]
    refine ⟨?_, fun hx ↦ ⟨g⁻¹ * x * g, by simpa using hNnorm.conj_mem x hx g⁻¹,
      by simp [MulAut.conj_apply, ← mul_assoc]⟩⟩
    rintro ⟨y, hy, rfl⟩; simpa [MulAut.conj_apply] using hNnorm.conj_mem y hy g
  have hNL₁ : N ≤ L₁ := le_inf hNH (by rw [← hNmap a]; exact map_mono hNK)
  have hNL₂ : N ≤ L₂ := le_inf hNK (by rw [← hNmap a⁻¹]; exact map_mono hNH)
  have hL₁map : L₁.map (MulAut.conj a⁻¹ : G →* G) = L₂ := by
    ext x; simp only [L₁, L₂, mem_map, mem_inf, MonoidHom.coe_ofClass, MulAut.conj_apply]
    refine ⟨?_, fun ⟨hxK, h', hh'H, h'eq⟩ ↦
      ⟨h', ⟨hh'H, a⁻¹ * h' * a, by rw [← h'eq] at hxK; simpa using hxK, by simp [← mul_assoc]⟩,
        by simpa using h'eq⟩⟩
    rintro ⟨y, ⟨hyH, k, hkK, hyk⟩, rfl⟩
    exact ⟨by rw [← hyk]; simpa [← mul_assoc] using hkK, y, hyH, rfl⟩
  have hrelN : N.relIndex L₂ = N.relIndex L₁ := by
    rw [← relIndex_map_map_of_injective (f := (MulAut.conj a⁻¹ : G →* G)) N L₁
      (MulAut.conj a⁻¹).injective, hNmap a⁻¹, hL₁map]
  have hNH_ne : N.relIndex H ≠ 0 :=
    fun h0 ↦ N.index_ne_zero (by rw [← relIndex_mul_index hNH, h0, zero_mul])
  have hNL₁_ne : N.relIndex L₁ ≠ 0 :=
    fun h0 ↦ hNH_ne (by rw [← relIndex_mul_relIndex N L₁ H hNL₁ inf_le_left, h0, zero_mul])
  have hL₁L₂ : L₁.relIndex H = L₂.relIndex K := mul_left_cancel₀ hNL₁_ne <| by
    rw [relIndex_mul_relIndex N L₁ H hNL₁ inf_le_left, hHN_KN,
      ← relIndex_mul_relIndex N L₂ K hNL₂ inf_le_left, hrelN]
  simpa only [L₁, L₂, inf_relIndex_left] using hL₁L₂

/-- If $H, K \le G$ have equal finite index in $G$, then there exists a finite left-$K$, right-$H$
transversal $S \subseteq G$ of cardinality $[G : H]$. -/
theorem exists_left_right_transversal_of_index_eq [H.FiniteIndex] [K.FiniteIndex]
    (h : H.index = K.index) :
    ∃ S : Set G, S.Finite ∧ Nat.card S = H.index ∧
      IsComplement S (K : Set G) ∧ IsComplement (H : Set G) S := by
  have hall : ∀ a : G, Nonempty (H ⧸ (H ⊓ K.map (MulAut.conj a : G →* G)).subgroupOf H ≃
        K ⧸ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K) := fun a ↦ by
    let N : Subgroup G := H.normalCore ⊓ K.normalCore; have hNnorm : N.Normal := inferInstance
    have hNconj : ∀ (g : G) (L : Subgroup G), N ≤ L → N ≤ L.map (MulAut.conj g : G →* G) :=
      fun g L hNL x hx ↦ mem_map.mpr ⟨g⁻¹ * x * g, hNL (by simpa using hNnorm.conj_mem x hx g⁻¹),
        by simp [← mul_assoc]⟩
    have _ : (H ⊓ K.map (MulAut.conj a : G →* G)).FiniteIndex :=
      finiteIndex_of_le (le_inf (inf_le_left.trans H.normalCore_le)
        (hNconj a K (inf_le_right.trans K.normalCore_le)))
    have _ : (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).FiniteIndex :=
      finiteIndex_of_le (le_inf (inf_le_right.trans K.normalCore_le)
        (hNconj a⁻¹ H (inf_le_left.trans H.normalCore_le)))
    let _ := Fintype.ofFinite (H ⧸ (H ⊓ K.map (MulAut.conj a : G →* G)).subgroupOf H)
    let _ := Fintype.ofFinite (K ⧸ (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).subgroupOf K)
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← index_eq_card, ← index_eq_card]
    change (H ⊓ K.map (MulAut.conj a : G →* G)).relIndex H =
      (K ⊓ H.map (MulAut.conj a⁻¹ : G →* G)).relIndex K
    rw [inf_relIndex_left, inf_relIndex_left]
    exact relIndex_map_conj_eq_of_index_eq h a
  obtain ⟨S, hSK, hHS⟩ := (exists_isComplement_left_right_iff H K).mpr hall
  exact ⟨S, hHS.finite_right, hHS.card_right, hSK, hHS⟩

/-- Finite-index subgroups $H, K \le G$ admit a left-$K$, right-$H$ transversal iff
$[G : H] = [G : K]$. -/
theorem exists_left_right_transversal_iff_index_eq [H.FiniteIndex] [K.FiniteIndex] :
    (∃ S : Set G, IsComplement S (K : Set G) ∧ IsComplement (H : Set G) S) ↔ H.index = K.index :=
  ⟨fun ⟨_, hSK, hHS⟩ ↦ index_eq_of_isComplement_left_right hSK hHS, fun h ↦ by
    obtain ⟨S, -, -, hSK, hHS⟩ := exists_left_right_transversal_of_index_eq h; exact ⟨S, hSK, hHS⟩⟩

/-- Miller's theorem: every finite-index subgroup $H \le G$ admits a finite pointed two-sided
transversal $S \subseteq G$ of cardinality $[G : H]$ with $1 \in S$. -/
theorem exists_isTwoSidedTransversal (H : Subgroup G) [H.FiniteIndex] :
    ∃ S : Set G, S.Finite ∧ Nat.card S = H.index ∧ H.IsTwoSidedTransversal S ∧ (1 : G) ∈ S := by
  obtain ⟨S₀, -, -, hL₀, hR₀⟩ := exists_left_right_transversal_of_index_eq (rfl : H.index = H.index)
  obtain ⟨S, hS, h1⟩ := IsTwoSidedTransversal.exists_one_mem ⟨S₀, hL₀, hR₀⟩
  exact ⟨S, hS.1.finite_left, hS.1.card_left, hS, h1⟩

@[to_additive] private lemma exists_nonprincipal_coset_matching [H.FiniteIndex] [K.FiniteIndex]
    (h : H.index = K.index) :
    ∃ e₀ : {q : G ⧸ H // q ≠ ((1 : G) : G ⧸ H)} ≃ {r : G ⧸ K // r ≠ ((1 : G) : G ⧸ K)},
      ∀ q : {q : G ⧸ H // q ≠ ((1 : G) : G ⧸ H)},
        ∃ g : G, (g : G ⧸ H) = q.val ∧ (g : G ⧸ K) = (e₀ q).val := by
  classical
  let N : Subgroup G := H.normalCore ⊓ K.normalCore
  have hNH : N ≤ H := inf_le_left.trans H.normalCore_le
  have hNK : N ≤ K := inf_le_right.trans K.normalCore_le
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K); have hm_eq : N.relIndex H = N.relIndex K :=
    mul_right_cancel₀ H.index_ne_zero (by rw [relIndex_mul_index hNH, h, relIndex_mul_index hNK])
  have hm_pos : 0 < N.relIndex H := Nat.pos_of_ne_zero fun h0 ↦
    N.index_ne_zero (by rw [← relIndex_mul_index hNH, h0, zero_mul])
  let qH0 : G ⧸ H := ((1 : G) : G ⧸ H); let qK0 : G ⧸ K := ((1 : G) : G ⧸ K)
  let z0 : G ⧸ N := ((1 : G) : G ⧸ N); have hz0H : quotientMapOfLE hNH z0 = qH0 := rfl
  have hz0K : quotientMapOfLE hNK z0 = qK0 := rfl; let LH := {q : G ⧸ H // q ≠ qH0}
  let LK := {r : G ⧸ K // r ≠ qK0}
  let Inc (q : G ⧸ H) (r : G ⧸ K) : Prop := ∃ g : G, (g : G ⧸ H) = q ∧ (g : G ⧸ K) = r
  have hInc_iff : ∀ q r, Inc q r ↔
      ∃ z : G ⧸ N, quotientMapOfLE hNH z = q ∧ quotientMapOfLE hNK z = r := fun q r ↦ by
    refine ⟨fun ⟨g, hgH, hgK⟩ ↦ ⟨(g : G ⧸ N), hgH, hgK⟩, ?_⟩
    rintro ⟨z, hzH, hzK⟩; induction z using QuotientGroup.induction_on with | H g =>
    exact ⟨g, hzH, hzK⟩
  let fibH (q : G ⧸ H) : Finset (G ⧸ N) := Finset.univ.filter fun z ↦ quotientMapOfLE hNH z = q
  let fibK (r : G ⧸ K) : Finset (G ⧸ N) := Finset.univ.filter fun z ↦ quotientMapOfLE hNK z = r
  have hcard_fibH : ∀ q, (fibH q).card = N.relIndex H := fun q ↦ by
    rw [← card_fiber_quotientMapOfLE hNH q, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ by simp [fibH])
  have hcard_fibK : ∀ r, (fibK r).card = N.relIndex H := fun r ↦ by
    rw [hm_eq, ← card_fiber_quotientMapOfLE hNK r, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ by simp [fibK])
  let t (q : LH) : Finset LK := Finset.univ.filter fun r : LK ↦ Inc q.val r.val
  have hHall : ∀ A : Finset LH, A.card ≤ (A.biUnion t).card := fun A ↦ by
    let A0 : Finset (G ⧸ H) := A.image Subtype.val
    have hA0_card : A0.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have hqH0_notMem : qH0 ∉ A0 := by rw [Finset.mem_image]; rintro ⟨q, -, hq⟩; exact q.property hq
    let B : Finset (G ⧸ K) := Finset.univ.filter fun r ↦ ∃ q ∈ A0, Inc q r
    have hBerase : (A.biUnion t).image Subtype.val = B.erase qK0 := by
      ext r; simp only [A0, B, t, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro ⟨r', ⟨q, hqA, hinc⟩, rfl⟩; exact ⟨r'.property, q.val, ⟨q, hqA, rfl⟩, hinc⟩
      · rintro ⟨hr0, _, ⟨q, hqA, rfl⟩, hinc⟩; exact ⟨⟨r, hr0⟩, ⟨q, hqA, hinc⟩, rfl⟩
    have hbiU_card : (A.biUnion t).card = (B.erase qK0).card := by
      rw [← hBerase, Finset.card_image_of_injective _ Subtype.val_injective]
    let UA : Finset (G ⧸ N) := A0.biUnion fibH; let UB : Finset (G ⧸ N) := B.biUnion fibK
    have hUA_card : UA.card = A.card * N.relIndex H := by
      rw [Finset.card_biUnion, Finset.sum_const_nat (fun q _ ↦ hcard_fibH q), hA0_card]
      exact fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hUB_card : UB.card = B.card * N.relIndex H := by
      rw [Finset.card_biUnion, Finset.sum_const_nat (fun r _ ↦ hcard_fibK r)]
      exact fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hsub : UA ⊆ UB := fun z hz ↦ by
      simp only [UA, fibH, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨q, hqA0, hzq⟩ := hz
      exact Finset.mem_biUnion.mpr ⟨quotientMapOfLE hNK z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hqA0, (hInc_iff q _).mpr ⟨z, hzq, rfl⟩⟩,
        by simp [fibK]⟩
    by_cases h0B : qK0 ∈ B
    · have hz0_UB : z0 ∈ UB :=
        Finset.mem_biUnion.mpr ⟨qK0, h0B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0K⟩⟩
      have hz0_nUA : z0 ∉ UA := by
        simp only [UA, fibH, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨q, hqA0, hzq⟩; exact hqH0_notMem ((hz0H.symm.trans hzq) ▸ hqA0)
      have hlt : UA.card < UB.card :=
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨z0, hz0_UB, hz0_nUA⟩)
      rw [hUA_card, hUB_card] at hlt
      have hAB_lt : A.card < B.card := Nat.lt_of_mul_lt_mul_right hlt
      rw [hbiU_card, Finset.card_erase_of_mem h0B]; omega
    · have hAB_le : A.card ≤ B.card := Nat.le_of_mul_le_mul_right
        (by rw [← hUA_card, ← hUB_card]; exact Finset.card_le_card hsub) hm_pos
      rwa [hbiU_card, Finset.erase_eq_of_notMem h0B]
  obtain ⟨σ₀, hσ₀_inj, hσ₀_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hcard_compl : ∀ (M : Subgroup G) [M.FiniteIndex] [Fintype (G ⧸ M)],
      Fintype.card {q : G ⧸ M // q ≠ ((1 : G) : G ⧸ M)} = M.index - 1 := fun M _ _ ↦ by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeEquivRight fun q : G ⧸ M ↦
      (by simp : q ≠ ((1 : G) : G ⧸ M) ↔ q ∈ Finset.univ.erase ((1 : G) : G ⧸ M))),
      Nat.card_eq_finsetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← index_eq_card]
  have hcard_LH_LK : Fintype.card LH = Fintype.card LK := by
    rw [hcard_compl H, hcard_compl K, h]
  let e₀ : LH ≃ LK := Equiv.ofBijective σ₀
    ((Fintype.bijective_iff_injective_and_card σ₀).mpr ⟨hσ₀_inj, hcard_LH_LK⟩)
  exact ⟨e₀, fun q ↦ by simpa [t, e₀] using hσ₀_mem q⟩

/-- Philip Hall's pointed common left transversal theorem: if $H, K \le G$ are finite-index
subgroups of an arbitrary group $G$ with $[G : H] = [G : K]$, then there exists a finite pointed
common left transversal $S \subseteq G$ of cardinality $[G : H]$ with $1 \in S$. -/
@[to_additive] theorem exists_isCommonLeftTransversal_of_index_eq [H.FiniteIndex] [K.FiniteIndex]
    (h : H.index = K.index) :
    ∃ S : Set G, S.Finite ∧ Nat.card S = H.index ∧
      IsCommonLeftTransversal H K S ∧ (1 : G) ∈ S := by
  classical
  obtain ⟨e₀, hInc_σ⟩ := exists_nonprincipal_coset_matching h
  let qH0 : G ⧸ H := ((1 : G) : G ⧸ H); let qK0 : G ⧸ K := ((1 : G) : G ⧸ K)
  let σ : G ⧸ H → G ⧸ K := fun q ↦ if hq : q = qH0 then qK0 else (e₀ ⟨q, hq⟩).val
  have hσ_bij : Function.Bijective σ := by
    refine ⟨fun q₁ q₂ heq ↦ ?_, fun r ↦ ?_⟩
    · by_cases h₁ : q₁ = qH0 <;> by_cases h₂ : q₂ = qH0
      · exact h₁.trans h₂.symm
      · simp only [σ, h₁, h₂, ↓reduceDIte] at heq; exact False.elim ((e₀ ⟨q₂,
        h₂⟩).property heq.symm)
      · simp only [σ, h₁, h₂, ↓reduceDIte] at heq; exact False.elim ((e₀ ⟨q₁, h₁⟩).property heq)
      · simp only [σ, h₁, h₂, ↓reduceDIte] at heq
        exact congrArg Subtype.val (e₀.injective (Subtype.ext heq))
    · by_cases hr : r = qK0
      · exact ⟨qH0, by simp [σ, hr]⟩
      · refine ⟨(e₀.symm ⟨r, hr⟩).val, ?_⟩
        have hne : (e₀.symm ⟨r, hr⟩).val ≠ qH0 := (e₀.symm ⟨r, hr⟩).property; simp [σ, hne]
  let eσ : G ⧸ H ≃ G ⧸ K := Equiv.ofBijective σ hσ_bij
  let f : G ⧸ H → G := fun q ↦ if hq : q = qH0 then 1 else (hInc_σ ⟨q, hq⟩).choose
  have hfH : ∀ q : G ⧸ H, (f q : G ⧸ H) = q := fun q ↦ by
    by_cases hq : q = qH0
    · simp [f, hq, qH0]
    · simp only [f, hq, ↓reduceDIte]; exact (hInc_σ ⟨q, hq⟩).choose_spec.1
  have hfK : ∀ q : G ⧸ H, (f q : G ⧸ K) = eσ q := fun q ↦ by
    by_cases hq : q = qH0
    · simp [f, eσ, σ, hq, qK0]
    · simp only [f, eσ, Equiv.ofBijective_apply, σ, hq, ↓reduceDIte]
      exact (hInc_σ ⟨q, hq⟩).choose_spec.2
  have hSH : IsComplement (Set.range f) H := isComplement_range_left hfH
  have hSK : IsComplement (Set.range f) K := by
    rw [← eσ.symm.surjective.range_comp f]
    exact isComplement_range_left fun r ↦ by
      change (f (eσ.symm r) : G ⧸ K) = r; rw [hfK, eσ.apply_symm_apply]
  exact ⟨Set.range f, hSH.finite_left, hSH.card_left, ⟨hSH, hSK⟩, ⟨qH0, by simp [f]⟩⟩

/-- Finite-index subgroups $H, K \le G$ admit a common left transversal iff $[G : H] = [G : K]$. -/
@[to_additive] theorem exists_isCommonLeftTransversal_iff_index_eq [H.FiniteIndex] [K.FiniteIndex] :
    (∃ S : Set G, IsCommonLeftTransversal H K S) ↔ H.index = K.index :=
  ⟨fun ⟨_, hS⟩ ↦ hS.index_eq, fun h ↦ by
    obtain ⟨S, -, -, hS, -⟩ := exists_isCommonLeftTransversal_of_index_eq h; exact ⟨S, hS⟩⟩

end MillerHall

section Witnesses

/-- Concrete `[Nontrivial]` non-normal witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$: the
non-normal index-$3$ subgroups $H = \langle (0\,1) \rangle$ and $K = \langle (0\,2) \rangle$ admit
$S = A_3$ as a pointed common left transversal and two-sided transversal of both $H$ and $K$,
whereas $\bot$ and $\top$ admit no common left transversal. -/
theorem perm_fin_three_common_twoSided_transversal_witness :
    let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap 0 1}
    let K : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap 0 2}
    let S : Set (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
    Nontrivial (Equiv.Perm (Fin 3)) ∧ ¬ H.Normal ∧ ¬ K.Normal ∧ H.index = 3 ∧ K.index = 3 ∧
      (1 : Equiv.Perm (Fin 3)) ∈ S ∧ IsCommonLeftTransversal H K S ∧
      H.IsTwoSidedTransversal S ∧ K.IsTwoSidedTransversal S ∧
      ∀ T : Set (Equiv.Perm (Fin 3)),
        ¬ IsCommonLeftTransversal (⊥ : Subgroup (Equiv.Perm (Fin 3)))
          (⊤ : Subgroup (Equiv.Perm (Fin 3))) T := by
  intro H K S
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hcardA : Nat.card (alternatingGroup (Fin 3)) = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have hswap_card : ∀ (j : Fin 3), (0 : Fin 3) ≠ j →
      Nat.card (Subgroup.closure {Equiv.swap (0 : Fin 3) j}) = 2 := fun j hne ↦ by
    rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers]
    exact orderOf_eq_prime (by ext x; fin_cases j <;> fin_cases x <;> decide)
      (fun h ↦ hne (by have := Equiv.Perm.ext_iff.mp h 0; simpa using this.symm))
  have hcardH : Nat.card H = 2 := hswap_card 1 (by decide)
  have hcardK : Nat.card K = 2 := hswap_card 2 (by decide)
  have hidxH : H.index = 3 := by have h := H.card_mul_index; rw [hcardH, hcardG] at h; omega
  have hidxK : K.index = 3 := by have h := K.card_mul_index; rw [hcardK, hcardG] at h; omega
  have hAH : (alternatingGroup (Fin 3)).IsComplement' H :=
    isComplement'_of_coprime (by rw [hcardA, hcardH, hcardG]) (by rw [hcardA, hcardH]; decide)
  have hAK : (alternatingGroup (Fin 3)).IsComplement' K :=
    isComplement'_of_coprime (by rw [hcardA, hcardK, hcardG]) (by rw [hcardA, hcardK]; decide)
  have hnot_norm : ∀ (j p : Fin 3), Equiv.swap (0 : Fin 3) j p = p →
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 j * (Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3))) p ≠
        p → ¬ (Subgroup.closure {Equiv.swap (0 : Fin 3) j}).Normal := fun j p hfix hmov hnorm ↦ by
    have hle : Subgroup.closure {Equiv.swap (0 : Fin 3) j} ≤
        MulAction.stabilizer (Equiv.Perm (Fin 3)) p := by
      rwa [Subgroup.closure_le, Set.singleton_subset_iff, SetLike.mem_coe,
        MulAction.mem_stabilizer_iff]
    exact hmov (MulAction.mem_stabilizer_iff.mp
      (hle (hnorm.conj_mem (Equiv.swap 0 j) (Subgroup.subset_closure rfl) (Equiv.swap 1 2))))
  have hnH : ¬ H.Normal := hnot_norm 1 2 (by decide) (by decide)
  have hnK : ¬ K.Normal := hnot_norm 2 1 (by decide) (by decide)
  have hnotCommon : ∀ T : Set (Equiv.Perm (Fin 3)),
      ¬ IsCommonLeftTransversal (⊥ : Subgroup (Equiv.Perm (Fin 3)))
          (⊤ : Subgroup (Equiv.Perm (Fin 3))) T := fun _ hT ↦ by
    have heq := hT.index_eq; rw [index_bot, hcardG, index_top] at heq; omega
  exact ⟨inferInstance, hnH, hnK, hidxH, hidxK, (alternatingGroup (Fin 3)).one_mem,
    ⟨hAH, hAK⟩, hAH.isTwoSidedTransversal, hAK.isTwoSidedTransversal, hnotCommon⟩

/-- Infinite-index Ore obstruction in the `[Nontrivial]` rational affine group
`TauCeti.AffineGroup ℚ` ($\mathbb{Q} \rtimes \mathbb{Q}^\times$): for the integer translation
subgroup $H \cong \mathbb{Z}$ and scaling element $a = (0, 2)$, one has
$[H : H \cap a H a^{-1}] = 2$ while $[H : H \cap a^{-1} H a] = 1$, so $H$ admits no two-sided
transversal and `[H.FiniteIndex]` in `Subgroup.exists_isTwoSidedTransversal` is sharp. -/
theorem affine_rat_ore_infinite_index_sharpness_witness :
    let H : Subgroup (TauCeti.AffineGroup ℚ) :=
      (SemidirectProduct.inl.comp (Int.castAddHom ℚ).toMultiplicative).range
    let a : TauCeti.AffineGroup ℚ := SemidirectProduct.inr (Units.mk0 (2 : ℚ) two_ne_zero)
    Nontrivial (TauCeti.AffineGroup ℚ) ∧ ¬ H.FiniteIndex ∧
      (H.map (MulAut.conj a).toMonoidHom).relIndex H = 2 ∧
      (H.map (MulAut.conj a⁻¹).toMonoidHom).relIndex H = 1 ∧
      ¬ ∃ S : Set (TauCeti.AffineGroup ℚ), H.IsTwoSidedTransversal S := by
  intro H a
  let φ : Multiplicative ℤ →* TauCeti.AffineGroup ℚ :=
    SemidirectProduct.inl.comp (Int.castAddHom ℚ).toMultiplicative
  have hφ_inj : Function.Injective φ := fun _ _ hxy ↦
    Multiplicative.toAdd.injective <| Int.cast_injective <|
      congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective hxy)
  have hnt : Nontrivial (TauCeti.AffineGroup ℚ) := ⟨1, a, fun h ↦ by
    have hr := congrArg (fun u : ℚˣ ↦ (u : ℚ)) (congrArg SemidirectProduct.right h)
    norm_num [a] at hr⟩
  let E : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
  have hH_eq : H = (⊤ : Subgroup (Multiplicative ℤ)).map φ := MonoidHom.range_eq_map φ
  have hmap_a : H.map (MulAut.conj a).toMonoidHom = E.map φ := by
    ext x
    simp only [H, E, φ, MonoidHom.mem_range, mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨Multiplicative.ofAdd (2 * z.toAdd), Subgroup.mem_zpowers_iff.mpr ⟨z.toAdd, ?_⟩, ?_⟩
      · apply Multiplicative.toAdd.injective; simp [mul_comm]
      · simp only [a, MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply,
          Int.coe_castAddHom, ← map_inv, ← SemidirectProduct.inl_aut]
        congr 1; ext; simp [TauCeti.affineAction_apply_toAdd]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      refine ⟨φ (Multiplicative.ofAdd k), ⟨Multiplicative.ofAdd k, rfl⟩, ?_⟩
      simp only [a, φ, MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply,
        Int.coe_castAddHom, ← map_inv, ← SemidirectProduct.inl_aut]
      congr 1; ext; simp [TauCeti.affineAction_apply_toAdd]; ring
  have hrel_a : (H.map (MulAut.conj a).toMonoidHom).relIndex H = 2 := by
    rw [hmap_a, hH_eq, relIndex_map_map_of_injective E ⊤ hφ_inj, relIndex_top_right,
      index_eq_two_iff]
    refine ⟨Multiplicative.ofAdd (1 : ℤ), fun b ↦ ?_⟩
    have hmem : ∀ u : Multiplicative ℤ, u ∈ E ↔ ∃ k : ℤ, k * 2 = u.toAdd := fun u ↦ by
      rw [Subgroup.mem_zpowers_iff]
      exact exists_congr fun k ↦ by rw [← Multiplicative.toAdd.injective.eq_iff]; simp
    simp only [hmem, toAdd_mul, toAdd_ofAdd]
    rcases Int.even_or_odd' b.toAdd with ⟨k, hk | hk⟩
    · exact Or.inr ⟨⟨k, by omega⟩, fun ⟨m, hm⟩ ↦ by omega⟩
    · exact Or.inl ⟨⟨k + 1, by omega⟩, fun ⟨m, hm⟩ ↦ by omega⟩
  have hle_inv : H ≤ H.map (MulAut.conj a⁻¹).toMonoidHom := by
    rintro _ ⟨z, rfl⟩
    rw [mem_map]
    refine ⟨φ (Multiplicative.ofAdd (2 * z.toAdd)), ⟨Multiplicative.ofAdd (2 * z.toAdd), rfl⟩, ?_⟩
    simp only [a, φ, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MonoidHom.comp_apply,
      AddMonoidHom.toMultiplicative_apply_apply, Int.coe_castAddHom, inv_inv, ← map_inv,
      ← SemidirectProduct.inl_aut_inv]
    congr 1; rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq]
    ext; simp [TauCeti.affineAction_apply_toAdd]
  have hrel_inv : (H.map (MulAut.conj a⁻¹).toMonoidHom).relIndex H = 1 :=
    relIndex_eq_one.mpr hle_inv
  have hnoS : ¬ ∃ S : Set (TauCeti.AffineGroup ℚ), H.IsTwoSidedTransversal S := fun hS ↦ by
    obtain ⟨e⟩ := (exists_isTwoSidedTransversal_iff H).mp hS a
    have hcard := Nat.card_congr e; rw [← index_eq_card, ← index_eq_card] at hcard
    change (H ⊓ H.map (MulAut.conj a).toMonoidHom).relIndex H =
      (H ⊓ H.map (MulAut.conj a⁻¹).toMonoidHom).relIndex H at hcard
    rw [inf_relIndex_left, inf_relIndex_left, hrel_a, hrel_inv] at hcard; omega
  have hinfIdx : ¬ H.FiniteIndex := fun hfin ↦ by
    obtain ⟨S, -, -, hS, -⟩ := @exists_isTwoSidedTransversal _ _ H hfin
    exact hnoS ⟨S, hS⟩
  exact ⟨hnt, hinfIdx, hrel_a, hrel_inv, hnoS⟩

end Witnesses

end Subgroup
