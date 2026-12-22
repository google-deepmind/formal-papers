module

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RepresentationTheory.Invariants

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.PGroup.ConjugateElements
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.PGroup.Quotient
import TauCeti.GroupTheory.PGroup.StableChiefSeries

/-!
# Quadratic Offenders, Timmesfeld's Replacement Theorem, and $F$-Module Conjectures

This module develops the theory of offenders, best offenders, quadratic elements and subgroups,
weakly closed abelian subgroups, Timmesfeld's replacement theorem, and the existence of weakly
closed quadratic offenders for representations of finite groups over $\mathbb{F}_p$, together with
the $F$-module reformulation of Oliver's $p$-group conjecture and the Quadratic Conjecture.

## Main declarations

- `Representation.subspaceFixed`, `Representation.offenderIndex`: fixed subspace $C_V(H)$ and
  offender index $j_H(V) = |H| \cdot |C_V(H)| / |V| \in \mathbb{Q}$, with conjugation invariance
  and submodularity (including its equality case).
- `Representation.IsOffender`, `Representation.IsFModule`, `Representation.IsBestOffender`,
  `Representation.IsQuadraticElem`, `Representation.IsQuadraticSubgroup`,
  `Representation.IsQuadraticOffender`, `Subgroup.IsWeaklyClosedAbelian`: core predicates and
  structural API.
- `Representation.exists_isQuadraticOffender_of_isBestOffender`,
  `Representation.isQuadraticOffender_of_minimal_offender`: Timmesfeld's replacement theorem.
- `Representation.exists_weaklyClosed_isQuadraticOffender_in_normal`,
  `Representation.exists_weaklyClosed_isQuadraticOffender`,
  `Representation.exists_weaklyClosed_isQuadraticOffender_le_normalClosure`: existence of weakly
  closed quadratic offenders attaining the maximal offender index in a normal subgroup.
- `Group.SatisfiesOliverFModuleConjecture`, `Group.OliverFModuleConjecture`,
  `Group.SatisfiesQuadraticConjecture`, `Group.QuadraticConjecture`,
  `Group.satisfiesQuadraticConjecture_two`,
  `Group.satisfiesQuadraticConjecture_three_iff_oliverFModule`,
  `Group.oliverFModuleConjecture_of_quadraticConjecture`: conjecture predicates and small primes.
- `Representation.unipotentShear`, `Representation.unipotentShear_isFModule`,
  `Representation.unipotentShear_isQuadraticOffender_top`,
  `Representation.unipotentShear_isQuadraticElem_ofAdd_one`: unipotent shear witness on
  $\mathbb{F}_p^2$.

## References

* Jingjing Duan, Lijian An, *On quadratic conjecture*, arXiv:2309.10474 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped commutatorElement Polynomial

/-! ### Private Group-Theoretic and Cardinality Helpers -/

section PrivateHelpers

private lemma commute_of_commutator_eq_bot {G : Type*} [Group G] {A B : Subgroup G}
    (hcomm : ⁅A, B⁆ = ⊥) {a b : G} (ha : a ∈ A) (hb : b ∈ B) : a * b = b * a :=
  commutatorElement_eq_one_iff_mul_comm.mp
    (Subgroup.mem_bot.mp (hcomm ▸ Subgroup.commutator_mem_commutator ha hb))

private lemma le_normalizer_of_commutator_eq_bot {G : Type*} [Group G] {A B : Subgroup G}
    (hcomm : ⁅A, B⁆ = ⊥) : A ≤ Subgroup.normalizer B :=
  Subgroup.le_normalizer_iff.mpr fun _ ha _ hb ↦ by
    rwa [commute_of_commutator_eq_bot hcomm ha hb, mul_assoc, mul_inv_cancel, mul_one]

private lemma mem_sup_iff_exists_mul_of_commutator_eq_bot {G : Type*} [Group G] {A B : Subgroup G}
    (hcomm : ⁅A, B⁆ = ⊥) {x : G} : x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  simpa [Set.mem_mul] using Set.ext_iff.mp
    (Subgroup.coe_mul_of_left_le_normalizer_right A B (le_normalizer_of_commutator_eq_bot hcomm)) x

private lemma isMulCommutative_sup_of_commutator_eq_bot {G : Type*} [Group G] {A B : Subgroup G}
    (hA : IsMulCommutative ↥A) (hB : IsMulCommutative ↥B) (hcomm : ⁅A, B⁆ = ⊥) :
    IsMulCommutative ↥(A ⊔ B) := by
  refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
  obtain ⟨a₁, ha₁, b₁, hb₁, hx⟩ := (mem_sup_iff_exists_mul_of_commutator_eq_bot hcomm).mp x.property
  obtain ⟨a₂, ha₂, b₂, hb₂, hy⟩ := (mem_sup_iff_exists_mul_of_commutator_eq_bot hcomm).mp y.property
  have ha12 : a₁ * a₂ = a₂ * a₁ := congrArg Subtype.val (@mul_comm' ↥A _ hA ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)
  have hb12 : b₁ * b₂ = b₂ * b₁ := congrArg Subtype.val (@mul_comm' ↥B _ hB ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩)
  have hc12 := commute_of_commutator_eq_bot hcomm ha₁ hb₂
  have hc21 := commute_of_commutator_eq_bot hcomm ha₂ hb₁
  change x.val * y.val = y.val * x.val; rw [← hx, ← hy]
  calc (a₁ * b₁) * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by group
    _ = (a₁ * a₂) * (b₁ * b₂) := by rw [← hc21]; group
    _ = a₂ * (a₁ * b₂) * b₁ := by rw [ha12, hb12]; group
    _ = (a₂ * b₂) * (a₁ * b₁) := by rw [hc12]; group

private lemma isElemAbelian_sup_of_commutator_eq_bot {p : ℕ} {G : Type*} [Group G]
    {A B : Subgroup G} (hA : A.IsElemAbelian p) (hB : B.IsElemAbelian p)
    (hcomm : ⁅A, B⁆ = ⊥) : (A ⊔ B).IsElemAbelian p := by
  refine ⟨isMulCommutative_sup_of_commutator_eq_bot hA.1 hB.1 hcomm, fun x hx ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_iff_exists_mul_of_commutator_eq_bot hcomm).mp hx
  rw [Commute.mul_pow (commute_of_commutator_eq_bot hcomm ha hb), hA.2 a ha, hB.2 b hb, one_mul]

private lemma isMulCommutative_of_le {G : Type*} [Group G] {A B : Subgroup G}
    (hle : A ≤ B) (hB : IsMulCommutative ↥B) : IsMulCommutative ↥A :=
  ⟨⟨fun x y ↦ Subtype.ext
    (congrArg (Subtype.val : ↥B →
        G) (@mul_comm' ↥B _ hB ⟨x.val, hle x.property⟩ ⟨y.val, hle y.property⟩))⟩⟩

private lemma natCard_sup_mul_natCard_inf_of_commutator_eq_bot {G : Type*} [Group G]
    {A B : Subgroup G} (hcomm : ⁅A, B⁆ = ⊥) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B := by
  have hle := le_normalizer_of_commutator_eq_bot hcomm
  have := Subgroup.normal_subgroupOf_of_le_normalizer hle
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hle
  have hrel : B.relIndex (A ⊔ B) = B.relIndex A :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient A B hle).toEquiv.symm
  have h1 : B.relIndex (A ⊔ B) * Nat.card ↥B = Nat.card ↥(A ⊔ B) := by
    simpa [inf_eq_left.mpr (le_sup_right : B ≤ A ⊔ B)] using Subgroup.relIndex_mul_card B (A ⊔ B)
  have h2 : B.relIndex A * Nat.card ↥(A ⊓ B) = Nat.card ↥A := by
    simpa [inf_comm] using Subgroup.relIndex_mul_card B A
  rw [← h1, mul_right_comm, hrel, h2]

private lemma natCard_submodule_sup_mul_inf {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (U W : Submodule k V) :
    Nat.card ↥(U ⊔ W) * Nat.card ↥(U ⊓ W) = Nat.card ↥U * Nat.card ↥W := by
  have hleW : W.toAddSubgroup ≤ (U ⊔ W).toAddSubgroup := fun _ hx ↦ Submodule.mem_sup_right hx
  have hrel : W.toAddSubgroup.relIndex (U ⊔ W).toAddSubgroup =
      W.toAddSubgroup.relIndex U.toAddSubgroup := by
    rw [Submodule.sup_toAddSubgroup]; exact AddSubgroup.relIndex_sup_right _ _
  have h1 : W.toAddSubgroup.relIndex (U ⊔ W).toAddSubgroup * Nat.card ↥W = Nat.card ↥(U ⊔ W) := by
    simpa [inf_eq_left.mpr hleW] using
      AddSubgroup.relIndex_mul_card W.toAddSubgroup (U ⊔ W).toAddSubgroup
  have h2 : W.toAddSubgroup.relIndex U.toAddSubgroup * Nat.card ↥(U ⊓ W) = Nat.card ↥U := by
    simpa [inf_comm] using AddSubgroup.relIndex_mul_card W.toAddSubgroup U.toAddSubgroup
  rw [← h1, mul_right_comm, hrel, h2]

private lemma eq_of_le_of_natCard_eq {S α : Type*} [SetLike S α] [Finite α]
    {A B : S} (hle : ∀ ⦃x : α⦄, x ∈ A → x ∈ B) (hcard : Nat.card ↥A = Nat.card ↥B) : A = B :=
  SetLike.coe_injective <| Set.eq_of_subset_of_ncard_le (show (A : Set α) ⊆ B from hle) (by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact hcard.ge)

private lemma natCard_lt_of_lt {S α : Type*} [SetLike S α] [Finite α]
    {A B : S} (hle : ∀ ⦃x : α⦄, x ∈ A → x ∈ B) (hne : A ≠ B) : Nat.card ↥A < Nat.card ↥B :=
  lt_of_le_of_ne
    (Nat.card_le_card_of_injective (Set.inclusion (show (A : Set α) ⊆ B from hle))
      (Set.inclusion_injective _))
    fun heq ↦ hne (eq_of_le_of_natCard_eq hle heq)

private lemma natCard_conj {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    Nat.card ↥(H.map (MulAut.conj g).toMonoidHom) = Nat.card ↥H :=
  (Nat.card_congr (H.equivMapOfInjective (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).toEquiv).symm

private lemma map_conj_mul {G : Type*} [Group G] (H : Subgroup G) (g₁ g₂ : G) :
    (H.map (MulAut.conj g₂).toMonoidHom).map (MulAut.conj g₁).toMonoidHom =
      H.map (MulAut.conj (g₁ * g₂)).toMonoidHom := by
  rw [Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply, mul_assoc]

private lemma map_conj_le_of_normal {G : Type*} [Group G] {N H : Subgroup G} [N.Normal]
    (hHN : H ≤ N) (g : G) : H.map (MulAut.conj g).toMonoidHom ≤ N :=
  fun _ ⟨x, hx, h⟩ ↦ h ▸ ‹N.Normal›.conj_mem x (hHN hx) g

private lemma map_conj_ne_bot {G : Type*} [Group G] {H : Subgroup G} (hH : H ≠ ⊥) (g : G) :
    H.map (MulAut.conj g).toMonoidHom ≠ ⊥ := fun hbot ↦ hH (eq_bot_iff.mpr fun x hx ↦ by
  have hx' : (MulAut.conj g) x ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_map_of_mem _ hx
  rw [Subgroup.mem_bot] at hx' ⊢
  exact (MulAut.conj g).injective (hx'.trans (map_one _).symm))

private lemma one_add_sq_zero_pow {R : Type*} [Ring R] {x : R} (hx : x ^ 2 = 0) :
    ∀ n : ℕ, (1 + x) ^ n = 1 + (n : R) * x
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, one_add_sq_zero_pow hx n, mul_add, add_mul, add_mul, one_mul, mul_one,
        mul_assoc, ← sq, hx, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      abel

end PrivateHelpers

/-! ### 1. Fixed Subspaces and the Offender Index -/

namespace Representation

section FixedAndIndex

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- The fixed subspace $C_V(H) = \{v \in V \mid \forall h \in H,\; \rho(h)v = v\}$ of a
representation $\rho$ under a subgroup $H \le G$. -/
noncomputable def subspaceFixed (ρ : Representation k G V) (H : Subgroup G) : Submodule k V :=
  Representation.invariants (ρ.comp H.subtype)

/-- Unfolding equation for `Representation.subspaceFixed`. -/
theorem subspaceFixed_def (ρ : Representation k G V) (H : Subgroup G) :
    ρ.subspaceFixed H = Representation.invariants (ρ.comp H.subtype) := (rfl)

/-- Membership in `ρ.subspaceFixed H` means being fixed by every element of `H`. -/
theorem mem_subspaceFixed_iff (ρ : Representation k G V) (H : Subgroup G) {v : V} :
    v ∈ ρ.subspaceFixed H ↔ ∀ h ∈ H, ρ h v = v := by
  rw [subspaceFixed_def, Representation.mem_invariants]
  exact ⟨fun hv h hh ↦ hv ⟨h, hh⟩, fun hv ⟨h, hh⟩ ↦ hv h hh⟩

/-- The trivial subgroup fixes the entire module. -/
@[simp]
theorem subspaceFixed_bot (ρ : Representation k G V) : ρ.subspaceFixed ⊥ = ⊤ := by
  ext v
  simp only [mem_subspaceFixed_iff, Subgroup.mem_bot, forall_eq, map_one, one_apply_eq_self,
    Submodule.mem_top]

/-- Larger subgroups have smaller fixed subspaces: `H ↦ ρ.subspaceFixed H` is antitone. -/
theorem subspaceFixed_antitone (ρ : Representation k G V) : Antitone ρ.subspaceFixed := by
  intro H₁ H₂ hle v hv
  rw [mem_subspaceFixed_iff] at hv ⊢
  exact fun h hh ↦ hv h (hle hh)

/-- The fixed subspace of a join of subgroups is the intersection of their fixed subspaces. -/
@[simp]
theorem subspaceFixed_sup (ρ : Representation k G V) (H K : Subgroup G) :
    ρ.subspaceFixed (H ⊔ K) = ρ.subspaceFixed H ⊓ ρ.subspaceFixed K := by
  refine le_antisymm
    (le_inf (ρ.subspaceFixed_antitone le_sup_left) (ρ.subspaceFixed_antitone le_sup_right)) ?_
  intro v ⟨hvH, hvK⟩
  rw [mem_subspaceFixed_iff]
  intro g hg
  refine Subgroup.closure_induction
    (p := fun x (_ : x ∈ Subgroup.closure ((H : Set G) ∪ (K : Set G))) ↦ ρ x v = v)
    ?_ (by simp) ?_ ?_ (Subgroup.sup_eq_closure H K ▸ hg)
  · rintro x (hx | hx)
    · exact (mem_subspaceFixed_iff ρ H).mp hvH x hx
    · exact (mem_subspaceFixed_iff ρ K).mp hvK x hx
  · intro x y _ _ hx hy; rw [map_mul, mul_apply_eq_comp, hy, hx]
  · intro x _ hx
    have hinv := congrArg (ρ x⁻¹) hx
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at hinv
    exact hinv.symm

/-- Conjugation by `g : G` induces a linear equivalence between `ρ.subspaceFixed H` and
`ρ.subspaceFixed (H.map (MulAut.conj g).toMonoidHom)`. -/
noncomputable def subspaceFixedConjEquiv (ρ : Representation k G V) (g : G) (H : Subgroup G) :
    ρ.subspaceFixed H ≃ₗ[k] ρ.subspaceFixed (H.map (MulAut.conj g).toMonoidHom) where
  toFun v := ⟨ρ g v.val, by
    rw [mem_subspaceFixed_iff]
    rintro _ ⟨h, hh, rfl⟩
    change (ρ (g * h * g⁻¹) * ρ g) v.val = ρ g v.val
    rw [← map_mul, show g * h * g⁻¹ * g = g * h by group, map_mul, mul_apply_eq_comp,
      (mem_subspaceFixed_iff ρ H).mp v.property h hh]⟩
  map_add' _ _ := Subtype.ext (map_add (ρ g) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (ρ g) _ _)
  invFun w := ⟨ρ g⁻¹ w.val, by
    rw [mem_subspaceFixed_iff]
    intro h hh
    have hw := (mem_subspaceFixed_iff ρ _).mp w.property (g * h * g⁻¹) ⟨h, hh, rfl⟩
    have h1 : (ρ g⁻¹ * ρ (g * h * g⁻¹)) w.val = ρ g⁻¹ w.val := by rw [mul_apply_eq_comp, hw]
    rwa [← map_mul, show g⁻¹ * (g * h * g⁻¹) = h * g⁻¹ by group, map_mul,
      mul_apply_eq_comp] at h1⟩
  left_inv v := Subtype.ext <| by
    change (ρ g⁻¹ * ρ g) v.val = v.val
    rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  right_inv w := Subtype.ext <| by
    change (ρ g * ρ g⁻¹) w.val = w.val
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- Conjugation preserves the cardinality of the fixed subspace: $|C_V(H^g)| = |C_V(H)|$. -/
theorem subspaceFixed_conj (ρ : Representation k G V) (g : G) (H : Subgroup G) :
    Nat.card ↥(ρ.subspaceFixed (H.map (MulAut.conj g).toMonoidHom)) =
      Nat.card ↥(ρ.subspaceFixed H) :=
  (Nat.card_congr (ρ.subspaceFixedConjEquiv g H).toEquiv).symm

end FixedAndIndex

section OffenderIndex

variable {p : ℕ} {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]

/-- The offender index $j_H(V) = \frac{|H| \cdot |C_V(H)|}{|V|} \in \mathbb{Q}$ of a subgroup
$H \le G$ on a $(\mathbb{Z}/p\mathbb{Z})$-representation $\rho$. -/
noncomputable def offenderIndex (ρ : Representation (ZMod p) G V) (H : Subgroup G) : ℚ :=
  (Nat.card ↥H * Nat.card ↥(ρ.subspaceFixed H) : ℚ) / (Nat.card V : ℚ)

/-- Unfolding equation for `Representation.offenderIndex`. -/
theorem offenderIndex_def (ρ : Representation (ZMod p) G V) (H : Subgroup G) :
    ρ.offenderIndex H =
      (Nat.card ↥H * Nat.card ↥(ρ.subspaceFixed H) : ℚ) / (Nat.card V : ℚ) := (rfl)

/-- The trivial subgroup has offender index $1$ on any finite module $V$. -/
@[simp]
theorem offenderIndex_bot [Finite V] (ρ : Representation (ZMod p) G V) :
    ρ.offenderIndex ⊥ = 1 := by
  have hV : (Nat.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [offenderIndex_def, subspaceFixed_bot, Nat.card_unique,
    Nat.card_congr Submodule.topEquiv.toEquiv]
  simp [hV]

/-- The offender index is invariant under ambient conjugation: $j_{H^g}(V) = j_H(V)$. -/
theorem offenderIndex_conj (ρ : Representation (ZMod p) G V) (g : G) (H : Subgroup G) :
    ρ.offenderIndex (H.map (MulAut.conj g).toMonoidHom) = ρ.offenderIndex H := by
  rw [offenderIndex_def, offenderIndex_def, natCard_conj, subspaceFixed_conj]

/-- For a finite module $V$, $1 \le j_H(V)$ holds iff $|V| \le |H| \cdot |C_V(H)|$. -/
theorem one_le_offenderIndex_iff [Finite V] (ρ : Representation (ZMod p) G V) (H : Subgroup G) :
    1 ≤ ρ.offenderIndex H ↔ Nat.card V ≤ Nat.card ↥H * Nat.card ↥(ρ.subspaceFixed H) := by
  have hVpos : (0 : ℚ) < Nat.card V := Nat.cast_pos.mpr Nat.card_pos
  rw [offenderIndex_def, one_le_div hVpos]
  exact_mod_cast Iff.rfl

/-- For finite $G$ and $V$, every subgroup has strictly positive offender index. -/
theorem offenderIndex_pos [Finite G] [Finite V] (ρ : Representation (ZMod p) G V)
    (H : Subgroup G) : 0 < ρ.offenderIndex H := by
  rw [offenderIndex_def]
  have hH : (0 : ℚ) < Nat.card ↥H := Nat.cast_pos.mpr Nat.card_pos
  have hC : (0 : ℚ) < Nat.card ↥(ρ.subspaceFixed H) := Nat.cast_pos.mpr Nat.card_pos
  have hV : (0 : ℚ) < Nat.card V := Nat.cast_pos.mpr Nat.card_pos
  positivity

/-- Submodularity of the offender index: if $|A \sqcup B| \cdot |A \sqcap B| = |A| \cdot |B|$,
then $j_A(V) \cdot j_B(V) \le j_{A \sqcup B}(V) \cdot j_{A \sqcap B}(V)$. -/
theorem offenderIndex_mul_le_of_card_sup_mul_card_inf [Finite V]
    (ρ : Representation (ZMod p) G V) {A B : Subgroup G}
    (hcard : Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B) :
    ρ.offenderIndex A * ρ.offenderIndex B ≤
      ρ.offenderIndex (A ⊔ B) * ρ.offenderIndex (A ⊓ B) := by
  have hle_sub : ρ.subspaceFixed A ⊔ ρ.subspaceFixed B ≤ ρ.subspaceFixed (A ⊓ B) :=
    sup_le (ρ.subspaceFixed_antitone inf_le_left) (ρ.subspaceFixed_antitone inf_le_right)
  have hcard_le : Nat.card ↥(ρ.subspaceFixed A ⊔ ρ.subspaceFixed B) ≤
      Nat.card ↥(ρ.subspaceFixed (A ⊓ B)) :=
    Nat.card_le_card_of_injective (Submodule.inclusion hle_sub)
      (Submodule.inclusion_injective hle_sub)
  have hmod := natCard_submodule_sup_mul_inf (ρ.subspaceFixed A) (ρ.subspaceFixed B)
  rw [← subspaceFixed_sup] at hmod
  have hfix : Nat.card ↥(ρ.subspaceFixed A) * Nat.card ↥(ρ.subspaceFixed B) ≤
      Nat.card ↥(ρ.subspaceFixed (A ⊔ B)) * Nat.card ↥(ρ.subspaceFixed (A ⊓ B)) := by
    rw [← hmod, mul_comm (Nat.card ↥(ρ.subspaceFixed (A ⊔ B)))]
    exact Nat.mul_le_mul_right _ hcard_le
  have hnat : (Nat.card ↥A * Nat.card ↥(ρ.subspaceFixed A)) *
      (Nat.card ↥B * Nat.card ↥(ρ.subspaceFixed B)) ≤
      (Nat.card ↥(A ⊔ B) * Nat.card ↥(ρ.subspaceFixed (A ⊔ B))) *
      (Nat.card ↥(A ⊓ B) * Nat.card ↥(ρ.subspaceFixed (A ⊓ B))) := by
    calc _ = (Nat.card ↥A * Nat.card ↥B) *
            (Nat.card ↥(ρ.subspaceFixed A) * Nat.card ↥(ρ.subspaceFixed B)) := by ring
      _ ≤ (Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B)) *
            (Nat.card ↥(ρ.subspaceFixed (A ⊔ B)) * Nat.card ↥(ρ.subspaceFixed (A ⊓ B))) := by
          rw [← hcard]; exact Nat.mul_le_mul_left _ hfix
      _ = _ := by ring
  have hVpos : (0 : ℚ) < (Nat.card V : ℚ) * (Nat.card V : ℚ) := by
    have : (0 : ℚ) < Nat.card V := Nat.cast_pos.mpr Nat.card_pos; positivity
  rw [offenderIndex_def, offenderIndex_def, offenderIndex_def, offenderIndex_def,
    div_mul_div_comm, div_mul_div_comm, div_le_div_iff_of_pos_right hVpos]
  exact_mod_cast hnat

/-- Submodularity of the offender index for commuting subgroups (`⁅A, B⁆ = ⊥`). -/
theorem offenderIndex_mul_le_of_commutator_eq_bot [Finite V]
    (ρ : Representation (ZMod p) G V) {A B : Subgroup G} (hcomm : ⁅A, B⁆ = ⊥) :
    ρ.offenderIndex A * ρ.offenderIndex B ≤
      ρ.offenderIndex (A ⊔ B) * ρ.offenderIndex (A ⊓ B) :=
  ρ.offenderIndex_mul_le_of_card_sup_mul_card_inf
    (natCard_sup_mul_natCard_inf_of_commutator_eq_bot hcomm)

/-- Equality case of submodularity: when $|A \sqcup B| \cdot |A \sqcap B| = |A| \cdot |B|$ and
$j_A(V) \cdot j_B(V) = j_{A \sqcup B}(V) \cdot j_{A \sqcap B}(V)$, the fixed subspaces satisfy
$C_V(A) + C_V(B) = C_V(A \cap B)$. -/
theorem subspaceFixed_sup_eq_subspaceFixed_inf_of_offenderIndex_mul_eq [Finite G] [Finite V]
    (ρ : Representation (ZMod p) G V) {A B : Subgroup G}
    (hcard : Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B)
    (heq : ρ.offenderIndex A * ρ.offenderIndex B =
      ρ.offenderIndex (A ⊔ B) * ρ.offenderIndex (A ⊓ B)) :
    ρ.subspaceFixed A ⊔ ρ.subspaceFixed B = ρ.subspaceFixed (A ⊓ B) := by
  have hVne : ((Nat.card V : ℚ) * (Nat.card V : ℚ)) ≠ 0 := by
    have : (0 : ℚ) < Nat.card V := Nat.cast_pos.mpr Nat.card_pos; positivity
  rw [offenderIndex_def, offenderIndex_def, offenderIndex_def, offenderIndex_def,
    div_mul_div_comm, div_mul_div_comm, div_left_inj₀ hVne] at heq
  have hnat : (Nat.card ↥A * Nat.card ↥(ρ.subspaceFixed A)) *
      (Nat.card ↥B * Nat.card ↥(ρ.subspaceFixed B)) =
      (Nat.card ↥(A ⊔ B) * Nat.card ↥(ρ.subspaceFixed (A ⊔ B))) *
      (Nat.card ↥(A ⊓ B) * Nat.card ↥(ρ.subspaceFixed (A ⊓ B))) := by exact_mod_cast heq
  have hmod := natCard_submodule_sup_mul_inf (ρ.subspaceFixed A) (ρ.subspaceFixed B)
  rw [← subspaceFixed_sup] at hmod
  have hmul : (Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) * Nat.card ↥(ρ.subspaceFixed (A ⊔ B))) *
      Nat.card ↥(ρ.subspaceFixed A ⊔ ρ.subspaceFixed B) =
      (Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) * Nat.card ↥(ρ.subspaceFixed (A ⊔ B))) *
      Nat.card ↥(ρ.subspaceFixed (A ⊓ B)) := by
    calc _ = (Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B)) *
            (Nat.card ↥(ρ.subspaceFixed A ⊔ ρ.subspaceFixed B) *
              Nat.card ↥(ρ.subspaceFixed (A ⊔ B))) := by ring
      _ = (Nat.card ↥A * Nat.card ↥(ρ.subspaceFixed A)) *
            (Nat.card ↥B * Nat.card ↥(ρ.subspaceFixed B)) := by rw [hcard, hmod]; ring
      _ = _ := by rw [hnat]; ring
  exact eq_of_le_of_natCard_eq
    (sup_le (ρ.subspaceFixed_antitone inf_le_left) (ρ.subspaceFixed_antitone inf_le_right))
    (Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos) hmul)

/-- Equality case of submodularity for commuting subgroups (`⁅A, B⁆ = ⊥`). -/
theorem subspaceFixed_sup_eq_subspaceFixed_inf_of_commutator_eq_bot [Finite G] [Finite V]
    (ρ : Representation (ZMod p) G V) {A B : Subgroup G} (hcomm : ⁅A, B⁆ = ⊥)
    (heq : ρ.offenderIndex A * ρ.offenderIndex B =
      ρ.offenderIndex (A ⊔ B) * ρ.offenderIndex (A ⊓ B)) :
    ρ.subspaceFixed A ⊔ ρ.subspaceFixed B = ρ.subspaceFixed (A ⊓ B) :=
  ρ.subspaceFixed_sup_eq_subspaceFixed_inf_of_offenderIndex_mul_eq
    (natCard_sup_mul_natCard_inf_of_commutator_eq_bot hcomm) heq

end OffenderIndex

/-! ### 2. Offenders, $F$-Modules, Best Offenders, and Quadratic Elements/Subgroups -/

section OffendersAndQuadratic

variable {G V : Type*} [Group G] [AddCommGroup V]

/-- A subgroup $E \le G$ is an *offender* on $V$ if $E$ is nontrivial elementary abelian of
exponent dividing $p$ with $|V| \le |E| \cdot |C_V(E)|$. -/
def IsOffender (p : ℕ) [Module (ZMod p) V] (ρ : Representation (ZMod p) G V)
    (E : Subgroup G) : Prop :=
  E.IsElemAbelian p ∧ E ≠ ⊥ ∧ Nat.card V ≤ Nat.card ↥E * Nat.card ↥(ρ.subspaceFixed E)

/-- Unfolding equation for `Representation.IsOffender`. -/
theorem isOffender_def (p : ℕ) [Module (ZMod p) V] (ρ : Representation (ZMod p) G V)
    (E : Subgroup G) :
    ρ.IsOffender p E =
      (E.IsElemAbelian p ∧ E ≠ ⊥ ∧ Nat.card V ≤ Nat.card ↥E * Nat.card ↥(ρ.subspaceFixed E)) :=
  (rfl)

/-- Characterization of `Representation.IsOffender`. -/
@[grind =]
theorem isOffender_iff {p : ℕ} [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    {E : Subgroup G} :
    ρ.IsOffender p E ↔
      E.IsElemAbelian p ∧ E ≠ ⊥ ∧ Nat.card V ≤ Nat.card ↥E * Nat.card ↥(ρ.subspaceFixed E) :=
  (Iff.rfl)

/-- On a finite module $V$, $E$ is an offender iff it is nontrivial elementary abelian with
$1 \le j_E(V)$. -/
theorem isOffender_iff_one_le_offenderIndex {p : ℕ} [Module (ZMod p) V] [Finite V]
    (ρ : Representation (ZMod p) G V) (E : Subgroup G) :
    ρ.IsOffender p E ↔ E.IsElemAbelian p ∧ E ≠ ⊥ ∧ 1 ≤ ρ.offenderIndex E := by
  rw [isOffender_iff, one_le_offenderIndex_iff]

/-- Every offender on a finite module satisfies $1 \le j_E(V)$. -/
theorem IsOffender.one_le_offenderIndex {p : ℕ} [Module (ZMod p) V] [Finite V]
    {ρ : Representation (ZMod p) G V} {E : Subgroup G} (hE : ρ.IsOffender p E) :
    1 ≤ ρ.offenderIndex E :=
  ((isOffender_iff_one_le_offenderIndex ρ E).mp hE).2.2

/-- Conjugates of offenders are offenders. -/
theorem IsOffender.conj {p : ℕ} [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    {E : Subgroup G} (hE : ρ.IsOffender p E) (g : G) :
    ρ.IsOffender p (E.map (MulAut.conj g).toMonoidHom) :=
  ⟨hE.1.map _, map_conj_ne_bot hE.2.1 g, by rw [natCard_conj, subspaceFixed_conj]; exact hE.2.2⟩

/-- A representation $\rho$ is an *$F$-module* if it is faithful and admits an offender. -/
def IsFModule (p : ℕ) [Module (ZMod p) V] (ρ : Representation (ZMod p) G V) : Prop :=
  Function.Injective ρ ∧ ∃ E : Subgroup G, ρ.IsOffender p E

/-- Unfolding equation for `Representation.IsFModule`. -/
theorem isFModule_def (p : ℕ) [Module (ZMod p) V] (ρ : Representation (ZMod p) G V) :
    ρ.IsFModule p = (Function.Injective ρ ∧ ∃ E : Subgroup G, ρ.IsOffender p E) := (rfl)

/-- Characterization of `Representation.IsFModule`. -/
@[grind =]
theorem isFModule_iff {p : ℕ} [Module (ZMod p) V] {ρ : Representation (ZMod p) G V} :
    ρ.IsFModule p ↔ Function.Injective ρ ∧ ∃ E : Subgroup G, ρ.IsOffender p E := (Iff.rfl)

/-- A subgroup $E \le G$ is a *best offender* ($E \in \mathcal{P}(G, V)$) if $E$ is nontrivial
elementary abelian and maximizes $j_F(V)$ over all $F \le E$. -/
def IsBestOffender (p : ℕ) [Module (ZMod p) V] (ρ : Representation (ZMod p) G V)
    (E : Subgroup G) : Prop :=
  E.IsElemAbelian p ∧ E ≠ ⊥ ∧ ∀ F : Subgroup G, F ≤ E → ρ.offenderIndex F ≤ ρ.offenderIndex E

/-- Unfolding equation for `Representation.IsBestOffender`. -/
theorem isBestOffender_def (p : ℕ) [Module (ZMod p) V] (ρ : Representation (ZMod p) G V)
    (E : Subgroup G) :
    ρ.IsBestOffender p E =
      (E.IsElemAbelian p ∧ E ≠ ⊥ ∧
        ∀ F : Subgroup G, F ≤ E → ρ.offenderIndex F ≤ ρ.offenderIndex E) := (rfl)

/-- Characterization of `Representation.IsBestOffender`. -/
@[grind =]
theorem isBestOffender_iff {p : ℕ} [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    {E : Subgroup G} :
    ρ.IsBestOffender p E ↔
      E.IsElemAbelian p ∧ E ≠ ⊥ ∧
        ∀ F : Subgroup G, F ≤ E → ρ.offenderIndex F ≤ ρ.offenderIndex E := (Iff.rfl)

/-- Every best offender on a finite module is an offender (evaluating maximality at $F = \bot$). -/
theorem IsBestOffender.isOffender {p : ℕ} [Module (ZMod p) V] [Finite V]
    {ρ : Representation (ZMod p) G V} {E : Subgroup G} (hE : ρ.IsBestOffender p E) :
    ρ.IsOffender p E := by
  rw [isOffender_iff_one_le_offenderIndex]
  exact ⟨hE.1, hE.2.1, by have h := hE.2.2 ⊥ bot_le; rwa [offenderIndex_bot] at h⟩

/-- Conjugates of best offenders are best offenders. -/
theorem IsBestOffender.conj {p : ℕ} [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    {E : Subgroup G} (hE : ρ.IsBestOffender p E) (g : G) :
    ρ.IsBestOffender p (E.map (MulAut.conj g).toMonoidHom) := by
  refine ⟨hE.1.map _, map_conj_ne_bot hE.2.1 g, fun F hF ↦ ?_⟩
  let F' := F.map (MulAut.conj g⁻¹).toMonoidHom
  have hF' : F' ≤ E := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hF hx with ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  have hle := hE.2.2 F' hF'
  rw [offenderIndex_conj] at hle
  rwa [offenderIndex_conj]

/-- A representation of a finite group on a finite $(\mathbb{Z}/p\mathbb{Z})$-module is an
$F$-module iff it is faithful and admits a best offender. -/
theorem isFModule_iff_exists_isBestOffender {p : ℕ} [Module (ZMod p) V] [Finite G] [Finite V]
    (ρ : Representation (ZMod p) G V) :
    ρ.IsFModule p ↔ Function.Injective ρ ∧ ∃ E : Subgroup G, ρ.IsBestOffender p E := by
  refine ⟨fun ⟨hfaith, D, hD⟩ ↦ ⟨hfaith, ?_⟩, fun ⟨hfaith, E, hE⟩ ↦ ⟨hfaith, E, hE.isOffender⟩⟩
  classical
  have := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter fun F ↦ F ≤ D ∧ F ≠ ⊥
  obtain ⟨E, hES, hEmax⟩ := Finset.exists_max_image S (fun F ↦ ρ.offenderIndex F)
    ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ D, le_rfl, hD.2.1⟩⟩
  rcases Finset.mem_filter.mp hES with ⟨_, hED, hEne⟩
  refine ⟨E, hD.1.mono hED, hEne, fun F hFE ↦ ?_⟩
  by_cases hFbot : F = ⊥
  · subst hFbot; rw [offenderIndex_bot]
    exact hD.one_le_offenderIndex.trans
      (hEmax D (Finset.mem_filter.mpr ⟨Finset.mem_univ D, le_rfl, hD.2.1⟩))
  · exact hEmax F (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hFE.trans hED, hFbot⟩)

/-- An element $g \in G$ is *quadratic* on $V$ if $\mathrm{minpoly}_{\mathbb{F}_p}(\rho(g)) =
(X - 1)^2$. -/
def IsQuadraticElem {p : ℕ} [Module (ZMod p) V] (ρ : Representation (ZMod p) G V) (g : G) : Prop :=
  minpoly (ZMod p) (ρ g) = (Polynomial.X - 1) ^ 2

/-- Unfolding equation for `Representation.IsQuadraticElem`. -/
theorem isQuadraticElem_def {p : ℕ} [Module (ZMod p) V] (ρ : Representation (ZMod p) G V) (g : G) :
    ρ.IsQuadraticElem g = (minpoly (ZMod p) (ρ g) = (Polynomial.X - 1) ^ 2) := (rfl)

/-- For prime $p$, $g \in G$ is quadratic on $V$ iff $\rho(g) \neq 1$ and $(\rho(g) - 1)^2 = 0$. -/
@[grind =]
theorem isQuadraticElem_iff {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) G V) (g : G) :
    ρ.IsQuadraticElem g ↔ ρ g ≠ 1 ∧ ∀ v : V, (ρ g - 1) ((ρ g - 1) v) = 0 := by
  have hX1_eq : (Polynomial.X - 1 : (ZMod p)[X]) = Polynomial.X - Polynomial.C 1 := by simp
  have hX1_monic : (Polynomial.X - 1 : (ZMod p)[X]).Monic := hX1_eq ▸ Polynomial.monic_X_sub_C 1
  have hX1_deg : (Polynomial.X - 1 : (ZMod p)[X]).natDegree = 1 :=
    hX1_eq ▸ Polynomial.natDegree_X_sub_C 1
  have hX1_sq_monic : ((Polynomial.X - 1 : (ZMod p)[X]) ^ 2).Monic := hX1_monic.pow 2
  have hX1_sq_deg : ((Polynomial.X - 1 : (ZMod p)[X]) ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, hX1_deg, mul_one]
  constructor
  · intro hq; rw [isQuadraticElem_def] at hq
    have hsq : (ρ g - 1) ^ 2 = 0 := by
      have haeval : Polynomial.aeval (ρ g) ((Polynomial.X - 1 : (ZMod p)[X]) ^ 2) = 0 :=
        hq ▸ minpoly.aeval (ZMod p) (ρ g)
      simpa only [map_pow, map_sub, Polynomial.aeval_X, map_one] using haeval
    refine ⟨fun h1 ↦ ?_, fun v ↦ ?_⟩
    · have hdeg := Polynomial.natDegree_le_of_dvd
        (hq ▸ minpoly.dvd (ZMod p) (ρ g) (by simp [h1])) hX1_monic.ne_zero
      rw [hX1_sq_deg, hX1_deg] at hdeg; omega
    · simpa only [sq, mul_apply_eq_comp, LinearMap.zero_apply] using LinearMap.congr_fun hsq v
  · rintro ⟨hne, hquad⟩
    have hsq : (ρ g - 1) ^ 2 = 0 := by
      ext v; simpa only [sq, mul_apply_eq_comp, LinearMap.zero_apply] using hquad v
    have haeval : Polynomial.aeval (ρ g) ((Polynomial.X - 1 : (ZMod p)[X]) ^ 2) = 0 := by
      simpa only [map_pow, map_sub, Polynomial.aeval_X, map_one] using hsq
    rw [isQuadraticElem_def]; symm
    refine minpoly.unique (ZMod p) (ρ g) hX1_sq_monic haeval fun q hq_monic hq_eval ↦ ?_
    rw [Polynomial.degree_eq_natDegree hX1_sq_monic.ne_zero,
      Polynomial.degree_eq_natDegree hq_monic.ne_zero, Nat.cast_le, hX1_sq_deg]
    by_contra hlt; push Not at hlt
    have h1ne0 : (1 : Module.End (ZMod p) V) ≠ 0 := fun h10 ↦ hne <| by
      rw [← mul_one (ρ g), h10, mul_zero]
    rcases (by omega : q.natDegree = 0 ∨ q.natDegree = 1) with h0 | h1
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hq_monic h0, map_one] at hq_eval
      exact h1ne0 hq_eval
    · have hlead : q.coeff 1 = 1 := h1 ▸ hq_monic.coeff_natDegree
      have hq_lin : q = Polynomial.X + Polynomial.C (q.coeff 0) := by
        conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one h1.le, hlead, map_one, one_mul]
      rw [hq_lin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hq_eval
      have hrg : ρ g = -algebraMap (ZMod p) (Module.End (ZMod p) V) (q.coeff 0) :=
        eq_neg_of_add_eq_zero_left hq_eval
      have hscal : ρ g - 1 = ((-q.coeff 0 - 1 : ZMod p) • (1 : Module.End (ZMod p) V)) := by
        ext v; simp [hrg, Module.algebraMap_end_apply, sub_smul, neg_smul]
      have hsq' : ((-q.coeff 0 - 1 : ZMod p) ^ 2) • (1 : Module.End (ZMod p) V) = 0 := by
        rw [hscal, sq, smul_mul_smul_comm, mul_one, ← sq] at hsq; exact hsq
      have hcoeff0 : (-q.coeff 0 - 1 : ZMod p) ^ 2 = 0 := by
        by_contra hc
        have h10 := congrArg (((-q.coeff 0 - 1 : ZMod p) ^ 2)⁻¹ • ·) hsq'
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] at h10
        exact h1ne0 h10
      have hneg : -q.coeff 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hcoeff0)
      apply hne; ext v
      have : ρ g v = (-q.coeff 0) • v := by simp [hrg, Module.algebraMap_end_apply]
      rw [this, hneg, one_smul, one_apply_eq_self]

/-- On a faithful representation over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), every quadratic
element has order $p$. -/
theorem IsQuadraticElem.orderOf_eq_prime {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {ρ : Representation (ZMod p) G V} (hfaith : Function.Injective ρ) {g : G}
    (hg : ρ.IsQuadraticElem g) : orderOf g = p := by
  rcases (isQuadraticElem_iff ρ g).mp hg with ⟨hne, hquad⟩
  have hsq : (ρ g - 1) ^ 2 = 0 := by
    ext v; simpa only [sq, mul_apply_eq_comp, LinearMap.zero_apply] using hquad v
  have hpow : ρ (g ^ p) = 1 := by
    rw [map_pow, show ρ g = 1 + (ρ g - 1) by abel, one_add_sq_zero_pow hsq p]
    have hp0 : (p : Module.End (ZMod p) V) = 0 := by
      ext v; change (p • v : V) = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod p) p v, ZMod.natCast_self p, zero_smul]
    rw [hp0, zero_mul, add_zero]
  exact _root_.orderOf_eq_prime (hfaith (hpow.trans (map_one ρ).symm))
    (fun h ↦ hne (by rw [h, map_one]))

/-- On a faithful representation over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), a quadratic element
is nontrivial. -/
theorem IsQuadraticElem.ne_one {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {ρ : Representation (ZMod p) G V} (hfaith : Function.Injective ρ) {g : G}
    (hg : ρ.IsQuadraticElem g) : g ≠ 1 := fun h ↦ by
  have hord := hg.orderOf_eq_prime hfaith
  rw [h, orderOf_one] at hord
  exact (Fact.out : p.Prime).ne_one hord.symm

/-- On a faithful representation over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), a quadratic element
satisfies $g^p = 1$. -/
theorem IsQuadraticElem.pow_prime_eq_one {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {ρ : Representation (ZMod p) G V} (hfaith : Function.Injective ρ) {g : G}
    (hg : ρ.IsQuadraticElem g) : g ^ p = 1 := by
  rw [← hg.orderOf_eq_prime hfaith, pow_orderOf_eq_one]

private lemma conj_sub_one_mul {p : ℕ} [Module (ZMod p) V] (ρ : Representation (ZMod p) G V)
    (h x y : G) :
    (ρ (h * y * h⁻¹) - 1) * (ρ (h * x * h⁻¹) - 1) = ρ h * ((ρ y - 1) * (ρ x - 1)) * ρ h⁻¹ := by
  have h1 : ∀ z : G, ρ (h * z * h⁻¹) - 1 = ρ h * (ρ z - 1) * ρ h⁻¹ := fun z ↦ by
    simp only [map_mul, mul_sub, sub_mul, mul_one]; rw [← map_mul ρ h h⁻¹, mul_inv_cancel, map_one]
  rw [h1 y, h1 x]
  calc (ρ h * (ρ y - 1) * ρ h⁻¹) * (ρ h * (ρ x - 1) * ρ h⁻¹)
      = ρ h * ((ρ y - 1) * ((ρ h⁻¹ * ρ h) * (ρ x - 1))) * ρ h⁻¹ := by simp only [mul_assoc]
    _ = ρ h * ((ρ y - 1) * (ρ x - 1)) * ρ h⁻¹ := by
        rw [← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Conjugates of quadratic elements are quadratic. -/
theorem IsQuadraticElem.conj {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {ρ : Representation (ZMod p) G V} {g : G} (hg : ρ.IsQuadraticElem g) (h : G) :
    ρ.IsQuadraticElem (h * g * h⁻¹) := by
  rw [isQuadraticElem_iff] at hg ⊢
  refine ⟨fun h1 ↦ hg.1 ?_, fun v ↦ ?_⟩
  · have := congrArg (fun f : Module.End (ZMod p) V ↦ ρ h⁻¹ * f * ρ h) h1
    simp only [map_mul, mul_one, mul_assoc] at this
    calc ρ g = ρ h⁻¹ * (ρ h * (ρ g * (ρ h⁻¹ * ρ h))) := by
            rw [← map_mul, inv_mul_cancel, map_one, mul_one, ← mul_assoc, ← map_mul,
              inv_mul_cancel, map_one, one_mul]
      _ = ρ h⁻¹ * ρ h := this
      _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  · change ((ρ (h * g * h⁻¹) - 1) * (ρ (h * g * h⁻¹) - 1)) v = 0
    have h0 : (ρ g - 1) * (ρ g - 1) = 0 := by ext w; exact hg.2 w
    rw [conj_sub_one_mul, h0, mul_zero, zero_mul, LinearMap.zero_apply]

/-- Over $\mathbb{F}_2$, every involution on a faithful representation is quadratic. -/
theorem isQuadraticElem_of_orderOf_eq_two [Module (ZMod 2) V]
    {ρ : Representation (ZMod 2) G V} (hfaith : Function.Injective ρ)
    {g : G} (hg1 : g ≠ 1) (hg2 : g ^ 2 = 1) : ρ.IsQuadraticElem g := by
  rw [isQuadraticElem_iff]
  refine ⟨fun h ↦ hg1 (hfaith (h.trans (map_one ρ).symm)), fun v ↦ ?_⟩
  have htwo : ∀ w : V, w + w = 0 := fun w ↦ by
    rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2) 2 w, ZMod.natCast_self 2, zero_smul]
  have hsq : ρ g (ρ g v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, ← sq, hg2, map_one, one_apply_eq_self]
  have hsub : (ρ g - 1) ((ρ g - 1) v) = (v + v) - (ρ g v + ρ g v) := by
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, hsq]; abel
  rw [hsub, htwo v, htwo (ρ g v), sub_zero]

/-- A subgroup $E \le G$ acts *quadratically* on $V$ ($[V, E, E] = 0$) if
$(\rho(y) - 1)(\rho(x) - 1)v = 0$ for all $x, y \in E$ and $v \in V$. -/
def IsQuadraticSubgroup {p : ℕ} [Module (ZMod p) V] (ρ : Representation (ZMod p) G V)
    (E : Subgroup G) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ v : V, (ρ y - 1) ((ρ x - 1) v) = 0

/-- Unfolding equation for `Representation.IsQuadraticSubgroup`. -/
theorem isQuadraticSubgroup_def {p : ℕ} [Module (ZMod p) V] (ρ : Representation (ZMod p) G V)
    (E : Subgroup G) :
    ρ.IsQuadraticSubgroup E = (∀ x ∈ E, ∀ y ∈ E, ∀ v : V, (ρ y - 1) ((ρ x - 1) v) = 0) := (rfl)

/-- Characterization of `Representation.IsQuadraticSubgroup`. -/
@[grind =]
theorem isQuadraticSubgroup_iff {p : ℕ} [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    {E : Subgroup G} :
    ρ.IsQuadraticSubgroup E ↔ ∀ x ∈ E, ∀ y ∈ E, ∀ v : V, (ρ y - 1) ((ρ x - 1) v) = 0 := (Iff.rfl)

/-- A subgroup $E$ acts quadratically iff $(\rho(x) - 1)v \in C_V(E)$ for all $x \in E, v \in V$. -/
theorem isQuadraticSubgroup_iff_subspaceFixed {p : ℕ} [Module (ZMod p) V]
    (ρ : Representation (ZMod p) G V) (E : Subgroup G) :
    ρ.IsQuadraticSubgroup E ↔ ∀ x ∈ E, ∀ v : V, (ρ x - 1) v ∈ ρ.subspaceFixed E := by
  simp only [isQuadraticSubgroup_iff, mem_subspaceFixed_iff, LinearMap.sub_apply,
    one_apply_eq_self, sub_eq_zero]
  exact ⟨fun h x hx v y hy ↦ h x hx y hy v, fun h x hx y hy v ↦ h x hx v y hy⟩

/-- Every nontrivial element of a quadratic subgroup on a faithful representation is quadratic. -/
theorem IsQuadraticSubgroup.isQuadraticElem {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {ρ : Representation (ZMod p) G V} (hfaith : Function.Injective ρ) {E : Subgroup G}
    (hE : ρ.IsQuadraticSubgroup E) {x : G} (hx : x ∈ E) (hx1 : x ≠ 1) : ρ.IsQuadraticElem x :=
  (isQuadraticElem_iff ρ x).mpr
    ⟨fun h ↦ hx1 (hfaith (h.trans (map_one ρ).symm)), fun v ↦ hE x hx x hx v⟩

/-- Every subgroup of a quadratic subgroup is quadratic. -/
theorem IsQuadraticSubgroup.mono {p : ℕ} [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    {E₁ E₂ : Subgroup G} (hle : E₁ ≤ E₂) (hE₂ : ρ.IsQuadraticSubgroup E₂) :
    ρ.IsQuadraticSubgroup E₁ :=
  fun x hx y hy v ↦ hE₂ x (hle hx) y (hle hy) v

/-- Conjugates of quadratic subgroups are quadratic. -/
theorem IsQuadraticSubgroup.conj {p : ℕ} [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    {E : Subgroup G} (hE : ρ.IsQuadraticSubgroup E) (g : G) :
    ρ.IsQuadraticSubgroup (E.map (MulAut.conj g).toMonoidHom) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ v
  change ((ρ (g * y * g⁻¹) - 1) * (ρ (g * x * g⁻¹) - 1)) v = 0
  have h0 : (ρ y - 1) * (ρ x - 1) = 0 := by ext w; exact hE x hx y hy w
  rw [conj_sub_one_mul, h0, mul_zero, zero_mul, LinearMap.zero_apply]

private lemma isQuadraticSubgroup_sup_fixed_left {p : ℕ} [Module (ZMod p) V]
    {ρ : Representation (ZMod p) G V} {E₁ E₂ : Subgroup G} (hE₂ : ρ.IsQuadraticSubgroup E₂)
    (hcomm : ⁅E₁, E₂⁆ = ⊥) {x y : G} (hx : x ∈ E₁ ⊔ E₂) (hy : y ∈ E₁ ⊔ E₂)
    {v : V} (hv : v ∈ ρ.subspaceFixed E₁) : (ρ y - 1) ((ρ x - 1) v) = 0 := by
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := (mem_sup_iff_exists_mul_of_commutator_eq_bot hcomm).mp hx
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := (mem_sup_iff_exists_mul_of_commutator_eq_bot hcomm).mp hy
  have hv' : ∀ a ∈ E₁, ρ a v = v := (mem_subspaceFixed_iff ρ E₁).mp hv
  have hx_eq : (ρ (a₁ * b₁) - 1) v = (ρ b₁ - 1) v := by
    rw [LinearMap.sub_apply, one_apply_eq_self, commute_of_commutator_eq_bot hcomm ha₁ hb₁,
      map_mul, mul_apply_eq_comp, hv' a₁ ha₁, LinearMap.sub_apply, one_apply_eq_self]
  have hb₂_fix : ρ b₂ ((ρ b₁ - 1) v) = (ρ b₁ - 1) v :=
    sub_eq_zero.mp <| by
      simpa only [LinearMap.sub_apply, one_apply_eq_self] using hE₂ b₁ hb₁ b₂ hb₂ v
  have ha₂_fix : ρ a₂ ((ρ b₁ - 1) v) = (ρ b₁ - 1) v := by
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, hv' a₂ ha₂]
    rw [← mul_apply_eq_comp, ← map_mul, commute_of_commutator_eq_bot hcomm ha₂ hb₁,
      map_mul, mul_apply_eq_comp, hv' a₂ ha₂]
  rw [hx_eq, LinearMap.sub_apply, one_apply_eq_self, map_mul, mul_apply_eq_comp, hb₂_fix, ha₂_fix,
    sub_self]

/-- If two commuting quadratic subgroups $E_1, E_2 \le G$ satisfy $C_V(E_1) + C_V(E_2) = V$, then
their join $E_1 \sqcup E_2$ is quadratic. -/
theorem IsQuadraticSubgroup.sup_of_subspaceFixed_sup_eq_top {p : ℕ} [Module (ZMod p) V]
    {ρ : Representation (ZMod p) G V} {E₁ E₂ : Subgroup G}
    (hE₁ : ρ.IsQuadraticSubgroup E₁) (hE₂ : ρ.IsQuadraticSubgroup E₂)
    (hcomm : ⁅E₁, E₂⁆ = ⊥) (hsup : ρ.subspaceFixed E₁ ⊔ ρ.subspaceFixed E₂ = ⊤) :
    ρ.IsQuadraticSubgroup (E₁ ⊔ E₂) := by
  intro x hx y hy v
  have hv_mem : v ∈ ρ.subspaceFixed E₁ ⊔ ρ.subspaceFixed E₂ := hsup.symm ▸ Submodule.mem_top
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv_mem
  have hcomm' : ⁅E₂, E₁⁆ = ⊥ := by rwa [Subgroup.commutator_comm]
  rw [map_add, map_add, isQuadraticSubgroup_sup_fixed_left hE₂ hcomm hx hy hv₁,
    isQuadraticSubgroup_sup_fixed_left hE₁ hcomm' (sup_comm E₁ E₂ ▸ hx) (sup_comm E₁ E₂ ▸ hy) hv₂,
    add_zero]

/-- A subgroup $E \le G$ is a *quadratic offender* if it is both an offender and quadratic. -/
def IsQuadraticOffender (p : ℕ) [Module (ZMod p) V] (ρ : Representation (ZMod p) G V)
    (E : Subgroup G) : Prop :=
  ρ.IsOffender p E ∧ ρ.IsQuadraticSubgroup E

/-- Unfolding equation for `Representation.IsQuadraticOffender`. -/
theorem isQuadraticOffender_def (p : ℕ) [Module (ZMod p) V] (ρ : Representation (ZMod p) G V)
    (E : Subgroup G) :
    ρ.IsQuadraticOffender p E = (ρ.IsOffender p E ∧ ρ.IsQuadraticSubgroup E) := (rfl)

/-- Characterization of `Representation.IsQuadraticOffender`. -/
@[grind =]
theorem isQuadraticOffender_iff {p : ℕ} [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    {E : Subgroup G} :
    ρ.IsQuadraticOffender p E ↔ ρ.IsOffender p E ∧ ρ.IsQuadraticSubgroup E := (Iff.rfl)

/-- Conjugates of quadratic offenders are quadratic offenders. -/
theorem IsQuadraticOffender.conj {p : ℕ} [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    {E : Subgroup G} (hE : ρ.IsQuadraticOffender p E) (g : G) :
    ρ.IsQuadraticOffender p (E.map (MulAut.conj g).toMonoidHom) :=
  ⟨hE.1.conj g, hE.2.conj g⟩

end OffendersAndQuadratic

end Representation

/-! ### Weakly Closed Abelian Subgroups -/

namespace Subgroup

section WeaklyClosed

variable {G : Type*} [Group G]

/-- An abelian subgroup $A \le G$ is *weakly closed* (in the sense of quadratic offender theory)
if $[A, A^g] = 1 \implies A^g = A$ for every $g \in G$. -/
def IsWeaklyClosedAbelian (A : Subgroup G) : Prop :=
  IsMulCommutative ↥A ∧
    ∀ g : G, ⁅A, A.map (MulAut.conj g).toMonoidHom⁆ = ⊥ →
      A.map (MulAut.conj g).toMonoidHom = A

/-- Unfolding equation for `Subgroup.IsWeaklyClosedAbelian`. -/
theorem isWeaklyClosedAbelian_def (A : Subgroup G) :
    A.IsWeaklyClosedAbelian =
      (IsMulCommutative ↥A ∧
        ∀ g : G, ⁅A, A.map (MulAut.conj g).toMonoidHom⁆ = ⊥ →
          A.map (MulAut.conj g).toMonoidHom = A) := (rfl)

/-- Characterization of `Subgroup.IsWeaklyClosedAbelian`. -/
@[grind =]
theorem isWeaklyClosedAbelian_iff {A : Subgroup G} :
    A.IsWeaklyClosedAbelian ↔
      IsMulCommutative ↥A ∧
        ∀ g : G, ⁅A, A.map (MulAut.conj g).toMonoidHom⁆ = ⊥ →
          A.map (MulAut.conj g).toMonoidHom = A := (Iff.rfl)

/-- If $A$ is weakly closed abelian and $[A, A^g] = 1$, then $A^g = A$. -/
theorem IsWeaklyClosedAbelian.conj_eq_of_commutator_eq_bot {A : Subgroup G}
    (hA : A.IsWeaklyClosedAbelian) {g : G}
    (hcomm : ⁅A, A.map (MulAut.conj g).toMonoidHom⁆ = ⊥) :
    A.map (MulAut.conj g).toMonoidHom = A :=
  hA.2 g hcomm

/-- If $A$ is weakly closed abelian and $[H, A, A] = 1$, then $H \le N_G(A)$. -/
theorem IsWeaklyClosedAbelian.mem_normalizer_of_commutator_commutator_eq_bot
    {A H : Subgroup G} (hA : A.IsWeaklyClosedAbelian) (hcomm : ⁅⁅H, A⁆, A⁆ = ⊥) :
    H ≤ Subgroup.normalizer A := by
  intro h hh
  have hAAh : ⁅A, A.map (MulAut.conj h).toMonoidHom⁆ = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    rintro a ha _ ⟨a', ha', rfl⟩
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    have hc1 := commute_of_commutator_eq_bot hcomm (Subgroup.commutator_mem_commutator hh ha') ha
    have hc2 : a * a' = a' * a := congrArg Subtype.val (@mul_comm' ↥A _ hA.1 ⟨a, ha⟩ ⟨a', ha'⟩)
    change a * ((MulAut.conj h) a') = ((MulAut.conj h) a') * a
    rw [show (MulAut.conj h) a' = ⁅h, a'⁆ * a' by
      simp [MulAut.conj_apply, commutatorElement_def, mul_assoc]]
    calc a * (⁅h, a'⁆ * a') = (a * ⁅h, a'⁆) * a' := by group
      _ = (⁅h, a'⁆ * a) * a' := by rw [← hc1]
      _ = ⁅h, a'⁆ * (a * a') := by group
      _ = ⁅h, a'⁆ * (a' * a) := by rw [hc2]
      _ = (⁅h, a'⁆ * a') * a := by group
  have heq := hA.conj_eq_of_commutator_eq_bot hAAh
  rw [Subgroup.mem_normalizer_iff]
  intro a
  refine ⟨fun ha ↦ ?_, fun hconj ↦ ?_⟩
  · have : (MulAut.conj h) a ∈ A.map (MulAut.conj h).toMonoidHom := Subgroup.mem_map_of_mem _ ha
    rwa [heq, MulAut.conj_apply] at this
  · rcases (heq.symm ▸ hconj : h * a * h⁻¹ ∈ A.map (MulAut.conj h).toMonoidHom) with ⟨b, hb, hba⟩
    rwa [← (MulAut.conj h).injective hba]

end WeaklyClosed

end Subgroup

/-! ### 3. Timmesfeld's Replacement Theorem -/

namespace Representation

section Timmesfeld

variable {p : ℕ} {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]

private lemma exists_nontrivial_fixed_in_quotient [Fact p.Prime] [Finite V]
    (ρ : Representation (ZMod p) G V) {F : Subgroup G} (hF : F.IsElemAbelian p)
    {W : Submodule (ZMod p) V} (hW_lt : W < ⊤)
    (hW_inv : ∀ x ∈ F, ∀ w ∈ W, ρ x w ∈ W) :
    ∃ v : V, v ∉ W ∧ ∀ x ∈ F, (ρ x - 1) v ∈ W := by
  have hFp : IsPGroup p ↥F := fun x ↦ ⟨1, by rw [pow_one]; exact hF.coe_pow_eq_one x⟩
  let instAct : MulAction ↥F (V ⧸ W) :=
    { smul := fun x ↦ Submodule.mapQ W W (ρ x.val) fun w hw ↦ hW_inv x.val x.property w hw
      one_smul := fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
        change Submodule.Quotient.mk (ρ 1 v) = Submodule.Quotient.mk v; simp
      mul_smul := fun x y q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
        change Submodule.Quotient.mk (ρ (x.val * y.val) v) =
            Submodule.Quotient.mk (ρ x.val (ρ y.val v))
        simp [map_mul] }
  have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hW_lt.ne
  have : Finite (V ⧸ W) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective W)
  have hQ_dvd : p ∣ Nat.card (V ⧸ W) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self p (Module.finrank_pos (R := ZMod p) (M := V ⧸ W)).ne'
  obtain ⟨q, hq_fix, hq_ne0⟩ :=
    hFp.exists_fixed_point_of_prime_dvd_card_of_fixed_point (V ⧸ W) hQ_dvd (fun _ ↦ map_zero _)
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
  refine ⟨v, fun hvW ↦ hq_ne0 ((Submodule.Quotient.mk_eq_zero W).mpr hvW).symm, fun x hx ↦ ?_⟩
  have hfix : (⟨x, hx⟩ : ↥F) • Submodule.Quotient.mk (p := W) v = Submodule.Quotient.mk v :=
    hq_fix ⟨x, hx⟩
  change Submodule.Quotient.mk (p := W) (ρ x v) = Submodule.Quotient.mk (p := W) v at hfix
  rwa [Submodule.Quotient.eq] at hfix

/-- **Timmesfeld's Replacement Theorem**: if $E \le G$ is a best offender on a finite
$(\mathbb{Z}/p\mathbb{Z})[G]$-module $V$ ($p$ prime, $G$ finite), then there exists a quadratic
best offender $F \le E$ with $j_F(V) = j_E(V)$. -/
theorem exists_isQuadraticOffender_of_isBestOffender [Fact p.Prime] [Finite G] [Finite V]
    (ρ : Representation (ZMod p) G V) {E : Subgroup G} (hE : ρ.IsBestOffender p E) :
    ∃ F : Subgroup G, F ≤ E ∧ ρ.IsBestOffender p F ∧ ρ.IsQuadraticOffender p F ∧
      ρ.offenderIndex F = ρ.offenderIndex E := by
  classical
  have := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) :=
    Finset.univ.filter fun K ↦ K ≤ E ∧ K ≠ ⊥ ∧ ρ.offenderIndex K = ρ.offenderIndex E
  have hSne : S.Nonempty := ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ E, le_rfl, hE.2.1, rfl⟩⟩
  obtain ⟨F, hFS, hFmin⟩ := Finset.exists_min_image S (fun K ↦ Nat.card ↥K) hSne
  rcases Finset.mem_filter.mp hFS with ⟨_, hFE, hFne, hFidx⟩
  have hF_elem : F.IsElemAbelian p := hE.1.mono hFE
  have hF_best : ρ.IsBestOffender p F :=
    ⟨hF_elem, hFne, fun K hKF ↦ hFidx.symm ▸ hE.2.2 K (hKF.trans hFE)⟩
  have hF_off : ρ.IsOffender p F := hF_best.isOffender
  refine ⟨F, hFE, hF_best, ⟨hF_off, ?_⟩, hFidx⟩
  by_contra hnotq
  let V₁ : Submodule (ZMod p) V := ρ.subspaceFixed F
  let V₂ : Submodule (ZMod p) V :=
    { carrier := {v : V | ∀ x ∈ F, (ρ x - 1) v ∈ V₁}
      zero_mem' := fun x _ ↦ by simp
      add_mem' := fun ha hb x hx ↦ by rw [map_add]; exact V₁.add_mem (ha x hx) (hb x hx)
      smul_mem' := fun c v hv x hx ↦ by rw [map_smul]; exact V₁.smul_mem c (hv x hx) }
  have hV₁_le_V₂ : V₁ ≤ V₂ := fun v hv x hx ↦ by
    have hxv : (ρ x - 1) v = 0 := by
      simp [LinearMap.sub_apply, (mem_subspaceFixed_iff ρ F).mp hv x hx]
    rw [hxv]; exact V₁.zero_mem
  have hV₂_lt : V₂ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hnotq <|
    (isQuadraticSubgroup_iff_subspaceFixed ρ F).mpr fun x hx v ↦
      (htop.symm ▸ Submodule.mem_top : v ∈ V₂) x hx
  have hFcomm : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x := fun x hx y hy ↦
    congrArg Subtype.val (@mul_comm' ↥F _ hF_elem.1 ⟨x, hx⟩ ⟨y, hy⟩)
  have hV₂_inv : ∀ x ∈ F, ∀ w ∈ V₂, ρ x w ∈ V₂ := fun x hx w hw y hy ↦ by
    have hcomm_op : (ρ y - 1) (ρ x w) = ρ x ((ρ y - 1) w) := by
      simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub]
      rw [← mul_apply_eq_comp, ← map_mul, hFcomm y hy x hx, map_mul, mul_apply_eq_comp]
    rw [hcomm_op, (mem_subspaceFixed_iff ρ F).mp (hw y hy) x hx]
    exact hw y hy
  obtain ⟨v, hv_not, hv_step⟩ := exists_nontrivial_fixed_in_quotient ρ hF_elem hV₂_lt hV₂_inv
  let U : Submodule (ZMod p) V :=
    Submodule.span (ZMod p) {w : V | ∃ x ∈ F, (ρ x - 1) v = w} ⊔ V₁
  have hU_lt : U < ⊤ := lt_of_le_of_lt
    (sup_le (Submodule.span_le.mpr fun _ ⟨x, hx, hxw⟩ ↦ hxw ▸ hv_step x hx) hV₁_le_V₂) hV₂_lt
  let V₁U : Submodule (ZMod p) ↥U := V₁.comap U.subtype
  have hmemU : ∀ x : ↥F, (ρ x.val - 1) v ∈ U := fun x ↦
    Submodule.mem_sup_left (Submodule.subset_span ⟨x.val, x.property, rfl⟩)
  let φ : ↥F →* Multiplicative (↥U ⧸ V₁U) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (V₁U.mkQ ⟨(ρ x.val - 1) v, hmemU x⟩)
      map_one' := by
        change Multiplicative.ofAdd (V₁U.mkQ ⟨(ρ 1 - 1) v, _⟩) = 1
        rw [show (⟨(ρ 1 - 1) v, hmemU 1⟩ : ↥U) = 0 from Subtype.ext (by simp), map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by
        rw [← ofAdd_add, ← map_add]
        congr 1; rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        change (ρ (x.val * y.val) - 1) v - ((ρ x.val - 1) v + (ρ y.val - 1) v) ∈ V₁
        have hdiff : (ρ (x.val * y.val) - 1) v - ((ρ x.val - 1) v + (ρ y.val - 1) v) =
            (ρ x.val - 1) ((ρ y.val - 1) v) := by
          simp only [map_mul, LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, map_sub]
          abel
        rw [hdiff]; exact hv_step y.val y.property x.val x.property }
  let B : Subgroup G := φ.ker.map F.subtype
  have hBF : B ≤ F := fun _ ⟨x, _, h⟩ ↦ h ▸ x.property
  have hmemB : ∀ x : ↥F, x ∈ φ.ker ↔ (ρ x.val - 1) v ∈ V₁ := fun x ↦ by
    change Multiplicative.ofAdd (V₁U.mkQ ⟨(ρ x.val - 1) v, hmemU x⟩) = 1 ↔ _
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rfl
  have hB_lt_F : B < F := lt_of_le_of_ne hBF fun hEq ↦ hv_not fun x hx ↦ by
    rcases (hEq.symm ▸ hx : x ∈ B) with ⟨y, hyker, hyx⟩
    exact (hmemB ⟨x, hx⟩).mp ((Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hyker)
  have hU_le_fixB : U ≤ ρ.subspaceFixed B := by
    refine sup_le (Submodule.span_le.mpr ?_) (ρ.subspaceFixed_antitone hBF)
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_subspaceFixed_iff]
    rintro _ ⟨x, hxker, rfl⟩
    have hxv := (mem_subspaceFixed_iff ρ F).mp ((hmemB x).mp hxker) y hy
    have hy0 : (ρ y - 1) ((ρ x.val - 1) v) = 0 := by
      rw [LinearMap.sub_apply, one_apply_eq_self, hxv, sub_self]
    have hcomm_op : (ρ x.val - 1) ((ρ y - 1) v) = (ρ y - 1) ((ρ x.val - 1) v) := by
      simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub]
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hFcomm x.val x.property
          y hy]
      abel
    have hx0 := hcomm_op.trans hy0
    simp only [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hx0
    exact hx0
  have hcardB : Nat.card ↥B = Nat.card ↥φ.ker :=
    (Nat.card_congr (φ.ker.equivMapOfInjective F.subtype F.subtype_injective).toEquiv).symm
  have : Finite (↥U ⧸ V₁U) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective V₁U)
  have : Finite (Multiplicative (↥U ⧸ V₁U)) := ‹Finite (↥U ⧸ V₁U)›
  have hcard_quot_le : Nat.card (↥F ⧸ φ.ker) ≤ Nat.card (↥U ⧸ V₁U) := by
    have hle := Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective φ)
    rwa [Nat.card_congr Multiplicative.toAdd] at hle
  have hcardF : Nat.card ↥F = Nat.card ↥B * Nat.card (↥F ⧸ φ.ker) := by
    rw [hcardB, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
  have hcardV₁U : Nat.card ↥V₁U = Nat.card ↥V₁ := Nat.card_congr
    { toFun := fun u ↦ ⟨u.val.val, u.property⟩,
      invFun := fun u ↦ ⟨⟨u.val, Submodule.mem_sup_right u.property⟩, u.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcardU : Nat.card ↥U = Nat.card ↥V₁ * Nat.card (↥U ⧸ V₁U) := by
    have h1 := AddSubgroup.card_mul_index V₁U.toAddSubgroup
    rw [AddSubgroup.index_eq_card] at h1
    change Nat.card ↥V₁U * Nat.card (↥U ⧸ V₁U) = Nat.card ↥U at h1
    rw [hcardV₁U] at h1; exact h1.symm
  have hcard_U_le_fixB : Nat.card ↥U ≤ Nat.card ↥(ρ.subspaceFixed B) :=
    Nat.card_le_card_of_injective (Submodule.inclusion hU_le_fixB)
      (Submodule.inclusion_injective hU_le_fixB)
  have hkey : Nat.card ↥F * Nat.card ↥V₁ ≤ Nat.card ↥B * Nat.card ↥U := by
    calc Nat.card ↥F * Nat.card ↥V₁
        = Nat.card ↥B * (Nat.card (↥F ⧸ φ.ker) * Nat.card ↥V₁) := by rw [hcardF]; ring
      _ ≤ Nat.card ↥B * (Nat.card (↥U ⧸ V₁U) * Nat.card ↥V₁) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard_quot_le)
      _ = Nat.card ↥B * Nat.card ↥U := by rw [hcardU, mul_comm (Nat.card ↥V₁)]
  have hBne : B ≠ ⊥ := fun hBbot ↦ by
    have hcardU_lt : Nat.card ↥U < Nat.card V := by
      have h1 := natCard_lt_of_lt hU_lt.le hU_lt.ne
      rwa [Nat.card_congr Submodule.topEquiv.toEquiv] at h1
    have hB1 : Nat.card ↥B = 1 := by rw [hBbot]; exact Nat.card_unique
    rw [hB1, one_mul] at hkey
    exact (lt_of_le_of_lt hkey hcardU_lt).not_ge hF_off.2.2
  have hidx_le : ρ.offenderIndex F ≤ ρ.offenderIndex B := by
    have hVpos : (0 : ℚ) < Nat.card V := Nat.cast_pos.mpr Nat.card_pos
    rw [offenderIndex_def, offenderIndex_def, div_le_div_iff_of_pos_right hVpos]
    exact_mod_cast hkey.trans (Nat.mul_le_mul_left _ hcard_U_le_fixB)
  have hBidx : ρ.offenderIndex B = ρ.offenderIndex E :=
    le_antisymm (hE.2.2 B (hBF.trans hFE)) (hFidx ▸ hidx_le)
  exact (natCard_lt_of_lt hB_lt_F.le hB_lt_F.ne).not_ge
    (hFmin B (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hBF.trans hFE, hBne, hBidx⟩))

/-- Corollary of Timmesfeld's replacement theorem: every minimal offender on a finite
$(\mathbb{Z}/p\mathbb{Z})[G]$-module is a quadratic offender. -/
theorem isQuadraticOffender_of_minimal_offender [Fact p.Prime] [Finite G] [Finite V]
    (ρ : Representation (ZMod p) G V) {E : Subgroup G} (hE : ρ.IsOffender p E)
    (hmin : ∀ F : Subgroup G, F < E → ¬ ρ.IsOffender p F) : ρ.IsQuadraticOffender p E := by
  have hbest : ρ.IsBestOffender p E := by
    refine ⟨hE.1, hE.2.1, fun F hFE ↦ ?_⟩
    rcases hFE.eq_or_lt with rfl | hlt
    · exact le_rfl
    · by_cases hFbot : F = ⊥
      · subst hFbot; rw [offenderIndex_bot]; exact hE.one_le_offenderIndex
      · have hnot := (isOffender_iff_one_le_offenderIndex ρ F).not.mp (hmin F hlt)
        have hlt1 : ρ.offenderIndex F < 1 := by
          by_contra hge; push Not at hge; exact hnot ⟨hE.1.mono hlt.le, hFbot, hge⟩
        exact hlt1.le.trans hE.one_le_offenderIndex
  obtain ⟨F, hFE, _, hFq, _⟩ := ρ.exists_isQuadraticOffender_of_isBestOffender hbest
  rcases hFE.eq_or_lt with rfl | hlt
  · exact hFq
  · exact False.elim (hmin F hlt hFq.1)

end Timmesfeld

/-! ### 4. Existence of Weakly Closed Quadratic Offenders -/

section WeaklyClosedOffender

variable {p : ℕ} {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]

private lemma offenderIndex_le_of_max_in_normal [Finite V]
    (ρ : Representation (ZMod p) G V) {N D : Subgroup G} (hD : ρ.IsOffender p D)
    (hDmax : ∀ H ≤ N, ρ.IsOffender p H → ρ.offenderIndex H ≤ ρ.offenderIndex D)
    {H : Subgroup G} (hHN : H ≤ N) (hH_elem : H.IsElemAbelian p) :
    ρ.offenderIndex H ≤ ρ.offenderIndex D := by
  by_cases hHbot : H = ⊥
  · subst hHbot; rw [offenderIndex_bot]; exact hD.one_le_offenderIndex
  · by_cases h1 : 1 ≤ ρ.offenderIndex H
    · exact hDmax H hHN ((isOffender_iff_one_le_offenderIndex ρ H).mpr ⟨hH_elem, hHbot, h1⟩)
    · push Not at h1; exact h1.le.trans hD.one_le_offenderIndex

/-- Existence of a weakly closed quadratic offender inside any normal subgroup $N \trianglelefteq G$
containing a maximal-index offender $D \le N$. -/
theorem exists_weaklyClosed_isQuadraticOffender_in_normal [Fact p.Prime] [Finite G] [Finite V]
    (ρ : Representation (ZMod p) G V) {N D : Subgroup G} [N.Normal]
    (hDN : D ≤ N) (hD : ρ.IsOffender p D)
    (hDmax : ∀ H ≤ N, ρ.IsOffender p H → ρ.offenderIndex H ≤ ρ.offenderIndex D) :
    ∃ E : Subgroup G, E ≤ N ∧ ρ.IsQuadraticOffender p E ∧ E.IsWeaklyClosedAbelian ∧
      ρ.offenderIndex E = ρ.offenderIndex D := by
  classical
  have := Fintype.ofFinite (Subgroup G)
  have hD_best : ρ.IsBestOffender p D :=
    ⟨hD.1, hD.2.1, fun F hFD ↦
      offenderIndex_le_of_max_in_normal ρ hD hDmax (hFD.trans hDN) (hD.1.mono hFD)⟩
  obtain ⟨F₀, hF₀D, _, hF₀q, hF₀idx⟩ := ρ.exists_isQuadraticOffender_of_isBestOffender hD_best
  let Q : Finset (Subgroup G) :=
    Finset.univ.filter fun E ↦
      E ≤ N ∧ ρ.IsQuadraticOffender p E ∧ ρ.offenderIndex E = ρ.offenderIndex D
  obtain ⟨E₀, hE₀Q, hE₀min⟩ := Finset.exists_min_image Q (fun E ↦ Nat.card ↥E)
    ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ F₀, hF₀D.trans hDN, hF₀q, hF₀idx⟩⟩
  rcases Finset.mem_filter.mp hE₀Q with ⟨_, hE₀N, hE₀q, hE₀idx⟩
  have h1le : 1 ≤ ρ.offenderIndex D := hD.one_le_offenderIndex
  rcases h1le.lt_or_eq with hj_gt | hj_eq
  · refine ⟨E₀, hE₀N, hE₀q, ⟨hE₀q.1.1.1, fun g hcomm ↦ ?_⟩, hE₀idx⟩
    let E₀g := E₀.map (MulAut.conj g).toMonoidHom
    have hsup_le : ρ.offenderIndex (E₀ ⊔ E₀g) ≤ ρ.offenderIndex D :=
      offenderIndex_le_of_max_in_normal ρ hD hDmax
        (sup_le hE₀N (map_conj_le_of_normal hE₀N g))
        (isElemAbelian_sup_of_commutator_eq_bot hE₀q.1.1 (hE₀q.1.1.map _) hcomm)
    have hinf_le : ρ.offenderIndex (E₀ ⊓ E₀g) ≤ ρ.offenderIndex D :=
      offenderIndex_le_of_max_in_normal ρ hD hDmax (inf_le_left.trans hE₀N)
        (hE₀q.1.1.mono inf_le_left)
    have hsub := ρ.offenderIndex_mul_le_of_commutator_eq_bot hcomm
    rw [offenderIndex_conj, hE₀idx] at hsub
    have hinf_eq : ρ.offenderIndex (E₀ ⊓ E₀g) = ρ.offenderIndex D := le_antisymm hinf_le <| by
      by_contra hlt; push Not at hlt
      exact (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right hsup_le (ρ.offenderIndex_pos _).le)
        (mul_lt_mul_of_pos_left hlt (ρ.offenderIndex_pos D))).not_ge hsub
    have hinf_ne : E₀ ⊓ E₀g ≠ ⊥ := fun hbot ↦ by
      rw [hbot, offenderIndex_bot] at hinf_eq; exact hj_gt.ne hinf_eq
    have hinf_Q : E₀ ⊓ E₀g ∈ Q := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, inf_le_left.trans hE₀N,
        ⟨(isOffender_iff_one_le_offenderIndex ρ _).mpr
            ⟨hE₀q.1.1.mono inf_le_left, hinf_ne, hinf_eq.symm ▸ h1le⟩,
          hE₀q.2.mono inf_le_left⟩, hinf_eq⟩
    have hinf_eq_E₀ : E₀ ⊓ E₀g = E₀ :=
      eq_of_le_of_natCard_eq (inf_le_left : E₀ ⊓ E₀g ≤ E₀) <| le_antisymm
        (Nat.card_le_card_of_injective (Subgroup.inclusion inf_le_left)
          (Subgroup.inclusion_injective inf_le_left)) (hE₀min (E₀ ⊓ E₀g) hinf_Q)
    exact (eq_of_le_of_natCard_eq (inf_eq_left.mp hinf_eq_E₀) (natCard_conj E₀ g).symm).symm
  · have hDidx1 : ρ.offenderIndex D = 1 := hj_eq.symm
    have hE₀idx1 : ρ.offenderIndex E₀ = 1 := hE₀idx.trans hDidx1
    let cE : G → Subgroup G := fun g ↦ E₀.map (MulAut.conj g).toMonoidHom
    have hT_in_Q : ∀ T : Finset G, T.Nonempty → IsMulCommutative ↥(T.sup cE) →
        T.sup cE ∈ Q := fun T hTne ↦ by
      induction hTne using Finset.Nonempty.cons_induction with
      | singleton g =>
        intro _; rw [Finset.sup_singleton]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_conj_le_of_normal hE₀N g,
          hE₀q.conj g, by rw [offenderIndex_conj, hE₀idx]⟩
      | cons g T' hgT' hT'ne ih =>
        intro hcomm_sup
        rw [Finset.cons_eq_insert, Finset.sup_insert] at hcomm_sup ⊢
        let M' := T'.sup cE
        let F := cE g
        have hM'_Q : M' ∈ Q := ih (isMulCommutative_of_le le_sup_right hcomm_sup)
        rcases Finset.mem_filter.mp hM'_Q with ⟨_, hM'N, hM'q, hM'idx⟩
        have hM'idx1 : ρ.offenderIndex M' = 1 := hM'idx.trans hDidx1
        have hFq : ρ.IsQuadraticOffender p F := hE₀q.conj g
        have hFN : F ≤ N := map_conj_le_of_normal hE₀N g
        have hFidx1 : ρ.offenderIndex F = 1 := by
          change ρ.offenderIndex (E₀.map (MulAut.conj g).toMonoidHom) = 1
          rw [offenderIndex_conj, hE₀idx1]
        by_cases hFle : F ≤ M'
        · rwa [sup_of_le_right hFle]
        · have hcomm_FM' : ⁅F, M'⁆ = ⊥ := by
            rw [eq_bot_iff, Subgroup.commutator_le]
            intro a ha b hb
            rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
            exact congrArg Subtype.val (@mul_comm' ↥(F ⊔ M') _ hcomm_sup
              ⟨a, Subgroup.mem_sup_left ha⟩ ⟨b, Subgroup.mem_sup_right hb⟩)
          have hsup_elem : (F ⊔ M').IsElemAbelian p :=
            isElemAbelian_sup_of_commutator_eq_bot hFq.1.1 hM'q.1.1 hcomm_FM'
          have hsup_le1 : ρ.offenderIndex (F ⊔ M') ≤ 1 :=
            hDidx1 ▸ offenderIndex_le_of_max_in_normal ρ hD hDmax (sup_le hFN hM'N) hsup_elem
          have hinf_le1 : ρ.offenderIndex (F ⊓ M') ≤ 1 :=
            hDidx1 ▸ offenderIndex_le_of_max_in_normal ρ hD hDmax (inf_le_left.trans hFN)
              (hFq.1.1.mono inf_le_left)
          have hsub := ρ.offenderIndex_mul_le_of_commutator_eq_bot hcomm_FM'
          rw [hFidx1, hM'idx1, mul_one] at hsub
          have hsup_eq1 : ρ.offenderIndex (F ⊔ M') = 1 := le_antisymm hsup_le1 <| by
            have := mul_le_mul_of_nonneg_left hinf_le1 (ρ.offenderIndex_pos (F ⊔ M')).le; linarith
          have hinf_eq1 : ρ.offenderIndex (F ⊓ M') = 1 := le_antisymm hinf_le1 <| by
            have := mul_le_mul_of_nonneg_right hsup_le1 (ρ.offenderIndex_pos (F ⊓ M')).le; linarith
          have hinf_bot : F ⊓ M' = ⊥ := by
            by_contra hne
            have hinf_Q : F ⊓ M' ∈ Q := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, inf_le_left.trans hFN,
                ⟨(isOffender_iff_one_le_offenderIndex ρ _).mpr
                    ⟨hFq.1.1.mono inf_le_left, hne, hinf_eq1.ge⟩,
                  hFq.2.mono inf_le_left⟩, hinf_eq1.trans hDidx1.symm⟩
            have hcard_lt : Nat.card ↥(F ⊓ M') < Nat.card ↥E₀ := by
              have h1 := natCard_lt_of_lt (inf_le_left : F ⊓ M' ≤ F)
                (fun heq ↦ hFle (inf_eq_left.mp heq))
              rwa [natCard_conj] at h1
            exact hcard_lt.not_ge (hE₀min (F ⊓ M') hinf_Q)
          have hfix_top : ρ.subspaceFixed F ⊔ ρ.subspaceFixed M' = ⊤ := by
            have h := ρ.subspaceFixed_sup_eq_subspaceFixed_inf_of_commutator_eq_bot hcomm_FM'
              (by rw [hFidx1, hM'idx1, hsup_eq1, hinf_eq1])
            rwa [hinf_bot, subspaceFixed_bot] at h
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, sup_le hFN hM'N,
              ⟨(isOffender_iff_one_le_offenderIndex ρ _).mpr
                  ⟨hsup_elem, fun hbot ↦ hFq.1.2.1 (le_bot_iff.mp (le_sup_left.trans hbot.le)),
                    hsup_eq1.ge⟩,
                hFq.2.sup_of_subspaceFixed_sup_eq_top hM'q.2 hcomm_FM' hfix_top⟩,
              hsup_eq1.trans hDidx1.symm⟩
    let S : Finset (Subgroup G) :=
      Finset.univ.filter fun M ↦
        IsMulCommutative ↥M ∧ ∃ T : Finset G, T.Nonempty ∧ M = T.sup cE
    have hE₀S : E₀ ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ E₀, hE₀q.1.1.1, {1}, Finset.singleton_nonempty 1, by
        rw [Finset.sup_singleton]; ext x; simp [cE]⟩
    obtain ⟨M, hMS, hMmax⟩ := Finset.exists_max_image S (fun K ↦ Nat.card ↥K) ⟨E₀, hE₀S⟩
    rcases Finset.mem_filter.mp hMS with ⟨_, hMcomm, T, hTne, hMT⟩
    rcases Finset.mem_filter.mp (hMT.symm ▸ hT_in_Q T hTne (hMT ▸ hMcomm) : M ∈ Q) with
      ⟨_, hMN, hMq, hMidx⟩
    refine ⟨M, hMN, hMq, ⟨hMcomm, fun g hcomm ↦ ?_⟩, hMidx⟩
    have hMg_le : M.map (MulAut.conj g).toMonoidHom ≤ M := by
      have hmap_sup : (T.sup cE).map (MulAut.conj g).toMonoidHom = T.sup (fun h ↦ cE (g * h)) := by
        refine le_antisymm ?_ ?_
        · rw [Subgroup.map_le_iff_le_comap, Finset.sup_le_iff]
          intro h hh; rw [← Subgroup.map_le_iff_le_comap]
          change (E₀.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom ≤ _
          rw [map_conj_mul]; exact Finset.le_sup (f := fun k ↦ cE (g * k)) hh
        · rw [Finset.sup_le_iff]
          intro h hh; change E₀.map (MulAut.conj (g * h)).toMonoidHom ≤ _
          rw [← map_conj_mul]; exact Subgroup.map_mono (Finset.le_sup (f := cE) hh)
      rw [hMT, hmap_sup, ← hMT, Finset.sup_le_iff]
      intro h hh
      have hgh_le_Mg : cE (g * h) ≤ M.map (MulAut.conj g).toMonoidHom := by
        change E₀.map (MulAut.conj (g * h)).toMonoidHom ≤ _
        rw [← map_conj_mul, hMT]; exact Subgroup.map_mono (Finset.le_sup (f := cE) hh)
      have hcomm_gh : ⁅M, cE (g * h)⁆ = ⊥ :=
        le_bot_iff.mp ((Subgroup.commutator_mono le_rfl hgh_le_Mg).trans hcomm.le)
      have hsup_S : M ⊔ cE (g * h) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          isMulCommutative_sup_of_commutator_eq_bot hMcomm (hE₀q.1.1.map _).1 hcomm_gh,
          insert (g * h) T, Finset.insert_nonempty _ T, by rw [Finset.sup_insert, sup_comm, hMT]⟩
      have heq_sup : M = M ⊔ cE (g * h) :=
        eq_of_le_of_natCard_eq (le_sup_left : M ≤ M ⊔ cE (g * h)) <|
          le_antisymm
            (Nat.card_le_card_of_injective (Subgroup.inclusion le_sup_left)
              (Subgroup.inclusion_injective le_sup_left)) (hMmax _ hsup_S)
      exact le_sup_right.trans heq_sup.symm.le
    exact eq_of_le_of_natCard_eq hMg_le (natCard_conj M g)

/-- On any finite $F$-module, there exists a weakly closed quadratic offender attaining the
maximum offender index among all offenders of $G$. -/
theorem exists_weaklyClosed_isQuadraticOffender [Fact p.Prime] [Finite G] [Finite V]
    (ρ : Representation (ZMod p) G V) (hF : ρ.IsFModule p) :
    ∃ E : Subgroup G, ρ.IsQuadraticOffender p E ∧ E.IsWeaklyClosedAbelian ∧
      ∀ H : Subgroup G, ρ.IsOffender p H → ρ.offenderIndex H ≤ ρ.offenderIndex E := by
  classical
  have := Fintype.ofFinite (Subgroup G)
  obtain ⟨_, D₀, hD₀⟩ := hF
  let O : Finset (Subgroup G) := Finset.univ.filter fun H ↦ ρ.IsOffender p H
  obtain ⟨D, hDO, hDmax⟩ := Finset.exists_max_image O (fun H ↦ ρ.offenderIndex H)
    ⟨D₀, Finset.mem_filter.mpr ⟨Finset.mem_univ D₀, hD₀⟩⟩
  have hDmax' : ∀ H ≤ (⊤ : Subgroup G), ρ.IsOffender p H →
      ρ.offenderIndex H ≤ ρ.offenderIndex D :=
    fun H _ hH ↦ hDmax H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩)
  obtain ⟨E, _, hEq, hEwc, hEidx⟩ :=
    ρ.exists_weaklyClosed_isQuadraticOffender_in_normal (N := ⊤) le_top
      (Finset.mem_filter.mp hDO).2 hDmax'
  exact ⟨E, hEq, hEwc, fun H hH ↦ hEidx.symm ▸ hDmax' H le_top hH⟩

/-- Localized version in the normal closure: if $D$ attains the maximal offender index among all
offenders in $G$, then $\langle D^G \rangle$ contains a weakly closed quadratic offender $E$ with
$j_E(V) = j_D(V)$. -/
theorem exists_weaklyClosed_isQuadraticOffender_le_normalClosure [Fact p.Prime] [Finite G]
    [Finite V] (ρ : Representation (ZMod p) G V) {D : Subgroup G} (hD : ρ.IsOffender p D)
    (hDmax : ∀ H : Subgroup G, ρ.IsOffender p H → ρ.offenderIndex H ≤ ρ.offenderIndex D) :
    ∃ E : Subgroup G, E ≤ Subgroup.normalClosure (D : Set G) ∧ ρ.IsQuadraticOffender p E ∧
      E.IsWeaklyClosedAbelian ∧ ρ.offenderIndex E = ρ.offenderIndex D :=
  ρ.exists_weaklyClosed_isQuadraticOffender_in_normal
    (N := Subgroup.normalClosure (D : Set G)) Subgroup.subset_normalClosure hD
    fun H _ hH ↦ hDmax H hH

end WeaklyClosedOffender

end Representation

/-! ### 5. Conjecture Predicates, Small Primes, and Non-Vacuity Witness -/

namespace Group

universe u v

/-- A group $G$ satisfies the $F$-module reformulation of Oliver's $p$-group conjecture if for
every finite $F$-module $V$ over $\mathbb{Z}/p\mathbb{Z}$, some $1 \neq g \in \Omega_1(Z(G))$ has
minimal polynomial dividing $(X - 1)^{p - 1}$. -/
def SatisfiesOliverFModuleConjecture (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ (V : Type v) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (ρ : Representation (ZMod p) G V), ρ.IsFModule p →
      ∃ g ∈ (Subgroup.center G).ohm p 1,
        g ≠ 1 ∧ minpoly (ZMod p) (ρ g) ∣ (Polynomial.X - 1) ^ (p - 1)

/-- Unfolding equation for `Group.SatisfiesOliverFModuleConjecture`. -/
theorem satisfiesOliverFModuleConjecture_def (p : ℕ) (G : Type u) [Group G] :
    SatisfiesOliverFModuleConjecture.{u, v} p G =
      (∀ (V : Type v) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
        (ρ : Representation (ZMod p) G V), ρ.IsFModule p →
          ∃ g ∈ (Subgroup.center G).ohm p 1,
            g ≠ 1 ∧ minpoly (ZMod p) (ρ g) ∣ (Polynomial.X - 1) ^ (p - 1)) := (rfl)

/-- Characterization of `Group.SatisfiesOliverFModuleConjecture`. -/
@[grind =]
theorem satisfiesOliverFModuleConjecture_iff (p : ℕ) (G : Type u) [Group G] :
    SatisfiesOliverFModuleConjecture.{u, v} p G ↔
      ∀ (V : Type v) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
        (ρ : Representation (ZMod p) G V), ρ.IsFModule p →
          ∃ g ∈ (Subgroup.center G).ohm p 1,
            g ≠ 1 ∧ minpoly (ZMod p) (ρ g) ∣ (Polynomial.X - 1) ^ (p - 1) := (Iff.rfl)

/-- **Oliver's $F$-module conjecture**: every finite $p$-group for an odd prime $p$ satisfies
`Group.SatisfiesOliverFModuleConjecture`. -/
def OliverFModuleConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
    ∀ (G : Type u) [Group G] [Finite G], IsPGroup p G → SatisfiesOliverFModuleConjecture.{u, v} p G

/-- Unfolding equation for `Group.OliverFModuleConjecture`. -/
theorem oliverFModuleConjecture_def : OliverFModuleConjecture.{u, v} =
    (∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ (G : Type u) [Group G] [Finite G],
      IsPGroup p G → SatisfiesOliverFModuleConjecture.{u, v} p G) := (rfl)

/-- Characterization of `Group.OliverFModuleConjecture`. -/
@[grind =]
theorem oliverFModuleConjecture_iff : OliverFModuleConjecture.{u, v} ↔
    ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ (G : Type u) [Group G] [Finite G],
      IsPGroup p G → SatisfiesOliverFModuleConjecture.{u, v} p G := (Iff.rfl)

/-- A group $G$ satisfies the Quadratic Conjecture at $p$ if for every finite $F$-module $V$ over
$\mathbb{Z}/p\mathbb{Z}$, $\Omega_1(Z(G))$ contains a quadratic element on $V$. -/
def SatisfiesQuadraticConjecture (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ (V : Type v) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (ρ : Representation (ZMod p) G V), ρ.IsFModule p →
      ∃ g ∈ (Subgroup.center G).ohm p 1, ρ.IsQuadraticElem g

/-- Unfolding equation for `Group.SatisfiesQuadraticConjecture`. -/
theorem satisfiesQuadraticConjecture_def (p : ℕ) (G : Type u) [Group G] :
    SatisfiesQuadraticConjecture.{u, v} p G =
      (∀ (V : Type v) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
        (ρ : Representation (ZMod p) G V), ρ.IsFModule p →
          ∃ g ∈ (Subgroup.center G).ohm p 1, ρ.IsQuadraticElem g) := (rfl)

/-- Characterization of `Group.SatisfiesQuadraticConjecture`. -/
@[grind =]
theorem satisfiesQuadraticConjecture_iff (p : ℕ) (G : Type u) [Group G] :
    SatisfiesQuadraticConjecture.{u, v} p G ↔
      ∀ (V : Type v) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
        (ρ : Representation (ZMod p) G V), ρ.IsFModule p →
          ∃ g ∈ (Subgroup.center G).ohm p 1, ρ.IsQuadraticElem g := (Iff.rfl)

/-- **The Quadratic Conjecture**: every finite $p$-group (for any prime $p$) satisfies
`Group.SatisfiesQuadraticConjecture`. -/
def QuadraticConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ (G : Type u) [Group G] [Finite G],
    IsPGroup p G → SatisfiesQuadraticConjecture.{u, v} p G

/-- Unfolding equation for `Group.QuadraticConjecture`. -/
theorem quadraticConjecture_def : QuadraticConjecture.{u, v} =
    (∀ (p : ℕ) [Fact p.Prime], ∀ (G : Type u) [Group G] [Finite G],
      IsPGroup p G → SatisfiesQuadraticConjecture.{u, v} p G) := (rfl)

/-- Characterization of `Group.QuadraticConjecture`. -/
@[grind =]
theorem quadraticConjecture_iff : QuadraticConjecture.{u, v} ↔
    ∀ (p : ℕ) [Fact p.Prime], ∀ (G : Type u) [Group G] [Finite G],
      IsPGroup p G → SatisfiesQuadraticConjecture.{u, v} p G := (Iff.rfl)

/-- Every finite $2$-group satisfies the Quadratic Conjecture. -/
theorem satisfiesQuadraticConjecture_two {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G) :
    SatisfiesQuadraticConjecture.{u, v} 2 G := by
  intro V _ _ _ ρ ⟨hfaith, E, hE⟩
  have : Nontrivial G := by
    by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    exact hE.2.1 (Subsingleton.elim E ⊥)
  obtain ⟨g, hgc, hord⟩ := hG.exists_mem_center_orderOf_eq_prime
  have hg1 : g ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hord; omega
  have hg2 : g ^ 2 = 1 := by rw [← hord, pow_orderOf_eq_one]
  exact ⟨g, Subgroup.mem_ohm_of_pow_eq_one hgc (by rw [pow_one]; exact hg2),
    Representation.isQuadraticElem_of_orderOf_eq_two hfaith hg1 hg2⟩

/-- At any odd prime $p$, `SatisfiesQuadraticConjecture p G` implies
`SatisfiesOliverFModuleConjecture p G`. -/
theorem satisfiesOliverFModuleConjecture_of_satisfiesQuadraticConjecture {p : ℕ} [Fact p.Prime]
    (hp : Odd p) {G : Type u} [Group G] (hQ : SatisfiesQuadraticConjecture.{u, v} p G) :
    SatisfiesOliverFModuleConjecture.{u, v} p G := by
  intro V _ _ _ ρ hF
  obtain ⟨g, hg_mem, hg_q⟩ := hQ V ρ hF
  have h2le : 2 ≤ p - 1 := by
    have hprime : p.Prime := Fact.out; rcases hp with ⟨k, hk⟩; have := hprime.two_le; omega
  refine ⟨g, hg_mem, hg_q.ne_one hF.1, ?_⟩
  rw [Representation.isQuadraticElem_def] at hg_q; rw [hg_q]; exact pow_dvd_pow _ h2le

/-- The Quadratic Conjecture implies Oliver's $F$-module conjecture. -/
theorem oliverFModuleConjecture_of_quadraticConjecture
    (hQ : QuadraticConjecture.{u, v}) : OliverFModuleConjecture.{u, v} :=
  fun p _ hp G _ _ hG ↦
    satisfiesOliverFModuleConjecture_of_satisfiesQuadraticConjecture hp (hQ p G hG)

/-- At $p = 3$, the Quadratic Conjecture and Oliver's $F$-module conjecture coincide. -/
theorem satisfiesQuadraticConjecture_three_iff_oliverFModule (G : Type u) [Group G] :
    SatisfiesQuadraticConjecture.{u, v} 3 G ↔ SatisfiesOliverFModuleConjecture.{u, v} 3 G := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨satisfiesOliverFModuleConjecture_of_satisfiesQuadraticConjecture ⟨1, rfl⟩,
    fun hO V _ _ _ ρ hF ↦ ?_⟩
  obtain ⟨g, hg_mem, hg1, hdvd⟩ := hO V ρ hF
  refine ⟨g, hg_mem, (Representation.isQuadraticElem_iff ρ g).mpr ?_⟩
  refine ⟨fun h1 ↦ hg1 (hF.1 (h1.trans (map_one ρ).symm)), fun v ↦ ?_⟩
  have hsq : (ρ g - 1) ^ 2 = 0 := by
    have haeval : Polynomial.aeval (ρ g) ((Polynomial.X - 1 : (ZMod 3)[X]) ^ 2) = 0 :=
      minpoly.dvd_iff.mp (show minpoly (ZMod 3) (ρ g) ∣ (Polynomial.X - 1) ^ 2 from hdvd)
    simpa only [map_pow, map_sub, Polynomial.aeval_X, map_one] using haeval
  simpa only [sq, mul_apply_eq_comp, LinearMap.zero_apply] using LinearMap.congr_fun hsq v

end Group

/-! ### Concrete Non-Vacuity Witness: Unipotent Shear on $\mathbb{F}_p^2$ -/

namespace Representation

/-- The unipotent shear representation of `Multiplicative (ZMod p)` on `Fin 2 → ZMod p`, sending
`ofAdd t` to the matrix `[[1, t], [0, 1]]`. -/
def unipotentShear (p : ℕ) :
    Representation (ZMod p) (Multiplicative (ZMod p)) (Fin 2 → ZMod p) where
  toFun g :=
    { toFun := fun v ↦ ![v 0 + Multiplicative.toAdd g * v 1, v 1]
      map_add' := fun u v ↦ funext fun i ↦ by fin_cases i <;> [ (simp [mul_add]; ring); simp ]
      map_smul' := fun r v ↦ funext fun i ↦ by fin_cases i <;> simp [mul_left_comm, mul_add] }
  map_one' := LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ funext fun i ↦ by
    fin_cases i <;> [ (simp [add_mul]; ring); simp ]

/-- Unfolding equation for `Representation.unipotentShear`. -/
theorem unipotentShear_def (p : ℕ) (g : Multiplicative (ZMod p)) (v : Fin 2 → ZMod p) :
    unipotentShear p g v = ![v 0 + Multiplicative.toAdd g * v 1, v 1] := (rfl)

/-- Pointwise evaluation of `Representation.unipotentShear`. -/
@[simp, grind =]
theorem unipotentShear_apply (p : ℕ) (g : Multiplicative (ZMod p)) (v : Fin 2 → ZMod p) :
    unipotentShear p g v = ![v 0 + Multiplicative.toAdd g * v 1, v 1] := (rfl)

/-- For every prime $p$, `⊤` is a quadratic offender for `unipotentShear p` with index $1$. -/
theorem unipotentShear_isQuadraticOffender_top (p : ℕ) [Fact p.Prime] :
    (unipotentShear p).IsQuadraticOffender p ⊤ := by
  have hsub_equiv : ↥((unipotentShear p).subspaceFixed ⊤) ≃ ZMod p :=
    { toFun := fun v ↦ v.val 0
      invFun := fun a ↦ ⟨![a, 0], (mem_subspaceFixed_iff _ _).mpr fun g _ ↦ by
        ext i; fin_cases i <;> simp⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        have h1 := congrFun ((mem_subspaceFixed_iff _ _).mp hv (Multiplicative.ofAdd (1 : ZMod p))
          (Subgroup.mem_top _)) 0
        simp only [unipotentShear_apply, toAdd_ofAdd, one_mul, Matrix.cons_val_zero,
          add_eq_left] at h1
        ext i; fin_cases i <;> simp [h1]
      right_inv := fun _ ↦ rfl }
  have hcard_fix : Nat.card ↥((unipotentShear p).subspaceFixed ⊤) = p := by
    rw [Nat.card_congr hsub_equiv, Nat.card_zmod]
  have hcard_top : Nat.card ↥(⊤ : Subgroup (Multiplicative (ZMod p))) = p := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hcard_V : Nat.card (Fin 2 → ZMod p) = p * p := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, sq]
  have hne : (⊤ : Subgroup (Multiplicative (ZMod p))) ≠ ⊥ := fun hbot ↦
    one_ne_zero <| Multiplicative.ofAdd.injective <|
      Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod p)))
  refine ⟨⟨Subgroup.isElemAbelian_top_multiplicative p (ZMod p), hne, by
    rw [hcard_V, hcard_top, hcard_fix]⟩, fun x _ y _ v ↦ ?_⟩
  have hstep : (unipotentShear p x - 1) v = ![Multiplicative.toAdd x * v 1, 0] := by
    ext i; fin_cases i <;> simp [LinearMap.sub_apply, one_apply_eq_self]
  rw [hstep]; ext i; fin_cases i <;> simp [LinearMap.sub_apply, one_apply_eq_self]

/-- For every prime $p$, `unipotentShear p` is a faithful $F$-module. -/
theorem unipotentShear_isFModule (p : ℕ) [Fact p.Prime] : (unipotentShear p).IsFModule p := by
  refine ⟨fun g₁ g₂ h ↦ ?_, ⊤, (unipotentShear_isQuadraticOffender_top p).1⟩
  have h0 := congrFun (LinearMap.congr_fun h ![0, 1]) 0
  simp only [unipotentShear_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    zero_add] at h0
  exact Multiplicative.toAdd.injective h0

/-- For every prime $p$, `Multiplicative.ofAdd 1` lies in $\Omega_1(Z(G))$ and acts quadratically
under `unipotentShear p`. -/
theorem unipotentShear_isQuadraticElem_ofAdd_one (p : ℕ) [Fact p.Prime] :
    Multiplicative.ofAdd (1 : ZMod p) ∈
      (Subgroup.center (Multiplicative (ZMod p))).ohm p 1 ∧
      (unipotentShear p).IsQuadraticElem (Multiplicative.ofAdd (1 : ZMod p)) := by
  have hmem_z : Multiplicative.ofAdd (1 : ZMod p) ∈ Subgroup.center (Multiplicative (ZMod p)) :=
    Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _
  have hpow : (Multiplicative.ofAdd (1 : ZMod p)) ^ (p ^ 1) = 1 := by
    rw [pow_one, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self p, ofAdd_zero]
  exact ⟨Subgroup.mem_ohm_of_pow_eq_one hmem_z hpow,
    (unipotentShear_isQuadraticOffender_top p).2.isQuadraticElem (unipotentShear_isFModule p).1
      (Subgroup.mem_top _) fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective h)⟩

end Representation

end
