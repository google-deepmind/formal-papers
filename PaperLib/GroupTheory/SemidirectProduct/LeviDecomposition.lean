module

public import PaperLib.GroupTheory.SemidirectProduct.OneParameterSubgroup
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.Group

/-!
# Levi Decompositions and Unipotent One-Parameter Generation

This module develops the group-theoretic theory of abstract Levi decompositions $G = L \ltimes U$
into a subgroup $L \le G$ and a normal subgroup $U \triangleleft G$, bridges them to lattice
complements, `Subgroup.IsComplement'`, quotient groups $G \mathbin{\mkern-1mu/\mkern-1mu} U \simeq*
L$, and Mathlib's external `SemidirectProduct` $U \rtimes L \simeq* G$, and proves the unipotent
one-parameter generation criterion $G = G^+ \iff L' = L \wedge L^+ = L$.

## Main declarations

- `LeviDecomposition`: predicate that $U \triangleleft G$, $L \sqcap U = \bot$, and every $g \in G$
  factors as $g = l u$ with $l \in L$ and $u \in U$.
- `leviDecomposition_iff_normal_and_isCompl`, `leviDecomposition_iff_normal_and_isComplement'`:
  characterizations of `LeviDecomposition` via `IsCompl L U` and `L.IsComplement' U`.
- `LeviDecomposition.leviFactor`, `LeviDecomposition.unipotentFactor`,
  `LeviDecomposition.leviProjection`, `LeviDecomposition.quotientUnipotentMulEquiv`,
  `LeviDecomposition.conjAutHom`, `LeviDecomposition.semidirectProductMulEquiv`: unique
  factorization $g = l u$, canonical surjective Levi projection $\pi_L : G \to* L$ with kernel $U$,
  quotient isomorphism $G / U \simeq* L$, conjugation action $L \to* \mathrm{MulAut}\, U$, and
  internal-external isomorphism $U \rtimes L \simeq* G$.
- `SemidirectProduct.leviDecomposition_range_inr_range_inl`: canonical `LeviDecomposition` of
  Mathlib's `SemidirectProduct` into the ranges of `SemidirectProduct.inr` and
  `SemidirectProduct.inl`.
- `LeviDecomposition.unipotentGeneratedSubgroup_top_eq_sup`,
  `LeviDecomposition.isGeneratedByUnipotentOneParameterSubgroups_top_iff`,
  `LeviDecomposition.derived_sup_unipotent_eq_top_of_unipotentGenerated`: the identity
  $G^+ = L^+ \sqcup U$ and the criterion $G = G^+ \iff L' = L \wedge L^+ = L$.
-/

@[expose] public section

section LeviDecompositionAndUnipotentGeneration

open PaperLib

variable {k G : Type*} [Group G]

/-- Let $G$ be a group and $L, U \le G$ be subgroups. Then $G$ has *Levi decomposition*
$G = L \ltimes U$ if $U$ is normal in $G$, $L \cap U = \bot$, and every $g \in G$ can be written as
$g = l u$ with $l \in L$ and $u \in U$. -/
def LeviDecomposition (L U : Subgroup G) : Prop :=
  U.Normal ∧ L ⊓ U = ⊥ ∧ ∀ g : G, ∃ l ∈ L, ∃ u ∈ U, g = l * u

/-- Definitional characterization of `LeviDecomposition`. -/
@[simp, grind =]
lemma leviDecomposition_iff {L U : Subgroup G} :
    LeviDecomposition L U ↔
      U.Normal ∧ L ⊓ U = ⊥ ∧ ∀ g : G, ∃ l ∈ L, ∃ u ∈ U, g = l * u :=
  Iff.rfl

namespace LeviDecomposition

variable {L U : Subgroup G}

/-- In a Levi decomposition $G = L \ltimes U$, the unipotent radical $U$ is a normal subgroup of
$G$. -/
lemma normal_unipotent (h : LeviDecomposition L U) : U.Normal :=
  h.1

/-- In a Levi decomposition $G = L \ltimes U$, the intersection $L \cap U$ is the trivial subgroup
$\bot$. -/
lemma inf_eq_bot (h : LeviDecomposition L U) : L ⊓ U = ⊥ :=
  h.2.1

/-- In a Levi decomposition $G = L \ltimes U$, every element $g \in G$ factors as $g = l u$ with
$l \in L$ and $u \in U$. -/
lemma exists_mul_eq (h : LeviDecomposition L U) (g : G) :
    ∃ l ∈ L, ∃ u ∈ U, g = l * u :=
  h.2.2 g

/-- In a Levi decomposition $G = L \ltimes U$, the join $L \sqcup U$ equals the whole group
$\top$. -/
lemma sup_eq_top (h : LeviDecomposition L U) : L ⊔ U = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rcases h.exists_mul_eq g with ⟨l, hl, u, hu, rfl⟩
  exact Subgroup.mul_mem_sup hl hu

/-- In a Levi decomposition $G = L \ltimes U$, the subgroups $L$ and $U$ are complements in the
subgroup lattice of $G$. -/
lemma isCompl (h : LeviDecomposition L U) : IsCompl L U :=
  ⟨disjoint_iff.mpr h.inf_eq_bot, codisjoint_iff.mpr h.sup_eq_top⟩

/-- In a Levi decomposition $G = L \ltimes U$, any element belonging to both $L$ and $U$ is equal
to $1$. -/
lemma eq_one_of_mem_of_mem (h : LeviDecomposition L U) {x : G} (hL : x ∈ L) (hU : x ∈ U) :
    x = 1 := by
  have hx : x ∈ (⊥ : Subgroup G) := h.inf_eq_bot ▸ ⟨hL, hU⟩
  exact Subgroup.mem_bot.mp hx

/-- Uniqueness of the Levi component in a Levi decomposition $g = l u$: if $l_1 u_1 = l_2 u_2$ with
$l_1, l_2 \in L$ and $u_1, u_2 \in U$, then $l_1 = l_2$. -/
lemma levi_eq_of_mul_eq (h : LeviDecomposition L U) {l₁ l₂ u₁ u₂ : G}
    (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (heq : l₁ * u₁ = l₂ * u₂) :
    l₁ = l₂ := by
  have h_inv : l₂⁻¹ * l₁ = u₂ * u₁⁻¹ := by
    calc
      l₂⁻¹ * l₁ = l₂⁻¹ * (l₁ * u₁) * u₁⁻¹ := by group
      _ = l₂⁻¹ * (l₂ * u₂) * u₁⁻¹ := by rw [heq]
      _ = u₂ * u₁⁻¹ := by group
  have hL : l₂⁻¹ * l₁ ∈ L := L.mul_mem (L.inv_mem hl₂) hl₁
  have hU : l₂⁻¹ * l₁ ∈ U := h_inv.symm ▸ U.mul_mem hu₂ (U.inv_mem hu₁)
  exact (inv_mul_eq_one.mp (h.eq_one_of_mem_of_mem hL hU)).symm

/-- Uniqueness of the unipotent component in a Levi decomposition $g = l u$: if $l_1 u_1 = l_2 u_2$
with $l_1, l_2 \in L$ and $u_1, u_2 \in U$, then $u_1 = u_2$. -/
lemma unipotent_eq_of_mul_eq (h : LeviDecomposition L U) {l₁ l₂ u₁ u₂ : G}
    (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (heq : l₁ * u₁ = l₂ * u₂) :
    u₁ = u₂ := by
  have hl : l₁ = l₂ := h.levi_eq_of_mul_eq hl₁ hl₂ hu₁ hu₂ heq
  subst hl
  exact mul_left_cancel heq

/-- Every element $g \in G$ decomposes uniquely as $g = l u$ with $l \in L$ and $u \in U$. -/
theorem existsUnique_mul_eq (h : LeviDecomposition L U) (g : G) :
    ∃! p : L × U, g = (p.1 : G) * (p.2 : G) := by
  rcases h.exists_mul_eq g with ⟨l, hl, u, hu, hgu⟩
  refine ⟨(⟨l, hl⟩, ⟨u, hu⟩), hgu, ?_⟩
  rintro ⟨⟨l', hl'⟩, ⟨u', hu'⟩⟩ hgu'
  have heq : l' * u' = l * u := hgu'.symm.trans hgu
  ext
  · exact h.levi_eq_of_mul_eq hl' hl hu' hu heq
  · exact h.unipotent_eq_of_mul_eq hl' hl hu' hu heq

/-- The unique Levi factor $l \in L$ in the decomposition $g = l u$ of $g \in G$. -/
noncomputable def leviFactor (h : LeviDecomposition L U) (g : G) : L :=
  (Classical.choose (h.existsUnique_mul_eq g)).1

/-- Definitional unfolding of `LeviDecomposition.leviFactor`. -/
lemma leviFactor_def (h : LeviDecomposition L U) (g : G) :
    h.leviFactor g = (Classical.choose (h.existsUnique_mul_eq g)).1 :=
  rfl

/-- The unique unipotent factor $u \in U$ in the decomposition $g = l u$ of $g \in G$. -/
noncomputable def unipotentFactor (h : LeviDecomposition L U) (g : G) : U :=
  (Classical.choose (h.existsUnique_mul_eq g)).2

/-- Definitional unfolding of `LeviDecomposition.unipotentFactor`. -/
lemma unipotentFactor_def (h : LeviDecomposition L U) (g : G) :
    h.unipotentFactor g = (Classical.choose (h.existsUnique_mul_eq g)).2 :=
  rfl

/-- For every $g \in G$, the product of its Levi factor `LeviDecomposition.leviFactor` and
unipotent factor `LeviDecomposition.unipotentFactor` equals $g$. -/
@[simp, grind =]
lemma mul_leviFactor_unipotentFactor (h : LeviDecomposition L U) (g : G) :
    (h.leviFactor g : G) * (h.unipotentFactor g : G) = g :=
  (Classical.choose_spec (h.existsUnique_mul_eq g)).1.symm

/-- If $g = l u$ with $l \in L$ and $u \in U$, then the Levi factor of $g$ is $l$. -/
lemma leviFactor_eq_of_mul_eq (h : LeviDecomposition L U) {g l u : G}
    (hl : l ∈ L) (hu : u ∈ U) (hg : g = l * u) :
    (h.leviFactor g : G) = l :=
  h.levi_eq_of_mul_eq (h.leviFactor g).property hl (h.unipotentFactor g).property hu
    ((h.mul_leviFactor_unipotentFactor g).trans hg)

/-- If $g = l u$ with $l \in L$ and $u \in U$, then the unipotent factor of $g$ is $u$. -/
lemma unipotentFactor_eq_of_mul_eq (h : LeviDecomposition L U) {g l u : G}
    (hl : l ∈ L) (hu : u ∈ U) (hg : g = l * u) :
    (h.unipotentFactor g : G) = u :=
  h.unipotent_eq_of_mul_eq (h.leviFactor g).property hl (h.unipotentFactor g).property hu
    ((h.mul_leviFactor_unipotentFactor g).trans hg)

/-- The Levi factor of an element $l \in L$ is $l$ itself. -/
@[simp]
lemma leviFactor_of_mem_levi (h : LeviDecomposition L U) {l : G} (hl : l ∈ L) :
    (h.leviFactor l : G) = l :=
  h.leviFactor_eq_of_mul_eq hl U.one_mem (mul_one l).symm

/-- The Levi factor of an element $u \in U$ is $1$. -/
@[simp]
lemma leviFactor_of_mem_unipotent (h : LeviDecomposition L U) {u : G} (hu : u ∈ U) :
    h.leviFactor u = 1 := by
  ext
  exact h.leviFactor_eq_of_mul_eq L.one_mem hu (one_mul u).symm

/-- The unipotent factor of an element $l \in L$ is $1$. -/
@[simp]
lemma unipotentFactor_of_mem_levi (h : LeviDecomposition L U) {l : G} (hl : l ∈ L) :
    h.unipotentFactor l = 1 := by
  ext
  exact h.unipotentFactor_eq_of_mul_eq hl U.one_mem (mul_one l).symm

/-- The unipotent factor of an element $u \in U$ is $u$ itself. -/
@[simp]
lemma unipotentFactor_of_mem_unipotent (h : LeviDecomposition L U) {u : G} (hu : u ∈ U) :
    (h.unipotentFactor u : G) = u :=
  h.unipotentFactor_eq_of_mul_eq L.one_mem hu (one_mul u).symm

/-- In a Levi decomposition $G = L \ltimes U$, the subgroups $L$ and $U$ satisfy Mathlib's
subgroup-complement predicate `Subgroup.IsComplement'`. -/
lemma isComplement' (h : LeviDecomposition L U) : L.IsComplement' U := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective,
    Function.bijective_iff_existsUnique]
  intro g
  simpa only [eq_comm (a := g)] using h.existsUnique_mul_eq g

end LeviDecomposition

/-- Subgroups $L, U \le G$ form a Levi decomposition $G = L \ltimes U$ if and only if $U$ is normal
in $G$ and $L, U$ are complements in the subgroup lattice of $G$. -/
theorem leviDecomposition_iff_normal_and_isCompl {L U : Subgroup G} :
    LeviDecomposition L U ↔ U.Normal ∧ IsCompl L U := by
  constructor
  · exact fun h ↦ ⟨h.normal_unipotent, h.isCompl⟩
  · rintro ⟨hU, hcompl⟩
    refine ⟨hU, disjoint_iff.mp hcompl.disjoint, fun g ↦ ?_⟩
    let S : Subgroup G :=
      { carrier := {x : G | ∃ l ∈ L, ∃ u ∈ U, x = l * u}
        one_mem' := ⟨1, L.one_mem, 1, U.one_mem, (mul_one 1).symm⟩
        mul_mem' := by
          rintro _ _ ⟨l₁, hl₁, u₁, hu₁, rfl⟩ ⟨l₂, hl₂, u₂, hu₂, rfl⟩
          refine ⟨l₁ * l₂, L.mul_mem hl₁ hl₂, l₂⁻¹ * u₁ * l₂ * u₂, ?_, by group⟩
          refine U.mul_mem ?_ hu₂
          simpa [mul_assoc] using hU.conj_mem u₁ hu₁ l₂⁻¹
        inv_mem' := by
          rintro _ ⟨l, hl, u, hu, rfl⟩
          refine ⟨l⁻¹, L.inv_mem hl, l * u⁻¹ * l⁻¹, hU.conj_mem u⁻¹ (U.inv_mem hu) l, by group⟩ }
    have hLS : L ≤ S := fun l hl ↦ ⟨l, hl, 1, U.one_mem, (mul_one l).symm⟩
    have hUS : U ≤ S := fun u hu ↦ ⟨1, L.one_mem, u, hu, (one_mul u).symm⟩
    have htop : (⊤ : Subgroup G) ≤ S := by
      rw [← codisjoint_iff.mp hcompl.codisjoint]
      exact sup_le hLS hUS
    exact htop (Subgroup.mem_top g)

/-- Subgroups $L, U \le G$ form a Levi decomposition $G = L \ltimes U$ if and only if $U$ is normal
in $G$ and $L$ is a subgroup complement of $U$ (`Subgroup.IsComplement'`). -/
theorem leviDecomposition_iff_normal_and_isComplement' {L U : Subgroup G} :
    LeviDecomposition L U ↔ U.Normal ∧ L.IsComplement' U := by
  refine ⟨fun h ↦ ⟨h.normal_unipotent, h.isComplement'⟩, fun ⟨hU, hcompl⟩ ↦ ⟨hU, ?_, fun g ↦ ?_⟩⟩
  · exact disjoint_iff.mp hcompl.disjoint
  · rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective] at hcompl
    obtain ⟨⟨⟨l, hl⟩, ⟨u, hu⟩⟩, hlu⟩ := hcompl.2 g
    exact ⟨l, hl, u, hu, hlu.symm⟩

namespace LeviDecomposition

variable {L U : Subgroup G}

/-- Multiplicativity of `LeviDecomposition.leviFactor` on products $g_1 g_2 \in G$. -/
lemma leviFactor_mul (h : LeviDecomposition L U) (g₁ g₂ : G) :
    h.leviFactor (g₁ * g₂) = h.leviFactor g₁ * h.leviFactor g₂ := by
  ext
  have hg₁ : g₁ = (h.leviFactor g₁ : G) * (h.unipotentFactor g₁ : G) :=
    (h.mul_leviFactor_unipotentFactor g₁).symm
  have hg₂ : g₂ = (h.leviFactor g₂ : G) * (h.unipotentFactor g₂ : G) :=
    (h.mul_leviFactor_unipotentFactor g₂).symm
  have hconj :
      (h.leviFactor g₂ : G)⁻¹ * (h.unipotentFactor g₁ : G) * (h.leviFactor g₂ : G) ∈ U := by
    simpa [mul_assoc] using
      h.normal_unipotent.conj_mem (h.unipotentFactor g₁ : G) (h.unipotentFactor g₁).property
        (h.leviFactor g₂ : G)⁻¹
  have hu_prod :
      ((h.leviFactor g₂ : G)⁻¹ * (h.unipotentFactor g₁ : G) * (h.leviFactor g₂ : G)) *
        (h.unipotentFactor g₂ : G) ∈ U :=
    U.mul_mem hconj (h.unipotentFactor g₂).property
  have hmul :
      g₁ * g₂ =
        ((h.leviFactor g₁ : G) * (h.leviFactor g₂ : G)) *
          (((h.leviFactor g₂ : G)⁻¹ * (h.unipotentFactor g₁ : G) * (h.leviFactor g₂ : G)) *
            (h.unipotentFactor g₂ : G)) := by
    calc
      g₁ * g₂ =
          ((h.leviFactor g₁ : G) * (h.unipotentFactor g₁ : G)) *
            ((h.leviFactor g₂ : G) * (h.unipotentFactor g₂ : G)) :=
        congr_arg₂ (· * ·) hg₁ hg₂
      _ = _ := by group
  exact h.leviFactor_eq_of_mul_eq
    (L.mul_mem (h.leviFactor g₁).property (h.leviFactor g₂).property) hu_prod hmul

/-- For $G = L \ltimes U$, the canonical Levi projection $\pi_L : G \to* L$ sending $g = l u$ to
$l \in L$. -/
noncomputable def leviProjection (h : LeviDecomposition L U) : G →* L where
  toFun := h.leviFactor
  map_one' := h.leviFactor_of_mem_unipotent U.one_mem
  map_mul' := h.leviFactor_mul

/-- Definitional unfolding of `LeviDecomposition.leviProjection`. -/
lemma leviProjection_def (h : LeviDecomposition L U) :
    h.leviProjection =
      { toFun := h.leviFactor
        map_one' := h.leviFactor_of_mem_unipotent U.one_mem
        map_mul' := h.leviFactor_mul } :=
  rfl

/-- Evaluation of the canonical Levi projection $\pi_L : G \to* L$ on $g \in G$. -/
@[simp, grind =]
lemma leviProjection_apply (h : LeviDecomposition L U) (g : G) :
    h.leviProjection g = h.leviFactor g :=
  rfl

/-- Coercion to $G$ of the canonical Levi projection $\pi_L(g)$ equals the Levi factor of $g$. -/
lemma coe_leviProjection_apply (h : LeviDecomposition L U) (g : G) :
    (h.leviProjection g : G) = (h.leviFactor g : G) :=
  congr_arg Subtype.val (h.leviProjection_apply g)

/-- The canonical Levi projection $\pi_L$ sends a product $l u$ with $l \in L$ and $u \in U$ to
$l$. -/
lemma leviProjection_mul_of_mem (h : LeviDecomposition L U) {l u : G}
    (hl : l ∈ L) (hu : u ∈ U) :
    (h.leviProjection (l * u) : G) = l := by
  rw [h.coe_leviProjection_apply]
  exact h.leviFactor_eq_of_mul_eq hl hu rfl

/-- Restricting the canonical Levi projection $\pi_L : G \to* L$ along `L.subtype` recovers the
identity homomorphism on $L$. -/
@[simp, grind =]
lemma leviProjection_comp_subtype (h : LeviDecomposition L U) :
    h.leviProjection.comp L.subtype = MonoidHom.id L := by
  ext ⟨l, hl⟩
  exact h.leviFactor_of_mem_levi hl

/-- The kernel of the canonical Levi projection $\pi_L : G \to* L$ is the unipotent radical $U$. -/
lemma ker_leviProjection (h : LeviDecomposition L U) :
    h.leviProjection.ker = U := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    have hg_eq := (h.mul_leviFactor_unipotentFactor g).symm
    have hl1 : (h.leviFactor g : G) = 1 := by
      rw [← h.coe_leviProjection_apply, hg, OneMemClass.coe_one]
    rw [hl1, one_mul] at hg_eq
    exact hg_eq ▸ (h.unipotentFactor g).property
  · intro hu
    rw [h.leviProjection_apply]
    exact h.leviFactor_of_mem_unipotent hu

/-- The canonical Levi projection $\pi_L : G \to* L$ is surjective. -/
lemma surjective_leviProjection (h : LeviDecomposition L U) :
    Function.Surjective h.leviProjection := by
  rintro ⟨l, hl⟩
  refine ⟨l, ?_⟩
  ext
  exact h.leviFactor_of_mem_levi hl

/-- Canonical multiplicative isomorphism $G / U \simeq* L$ induced by the Levi projection
$\pi_L : G \to* L$ when $G = L \ltimes U$. -/
noncomputable def quotientUnipotentMulEquiv (h : LeviDecomposition L U) [U.Normal] :
    G ⧸ U ≃* L :=
  (QuotientGroup.quotientMulEquivOfEq h.ker_leviProjection.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective h.leviProjection h.surjective_leviProjection)

/-- Definitional unfolding of `LeviDecomposition.quotientUnipotentMulEquiv`. -/
lemma quotientUnipotentMulEquiv_def (h : LeviDecomposition L U) [U.Normal] :
    h.quotientUnipotentMulEquiv =
      (QuotientGroup.quotientMulEquivOfEq h.ker_leviProjection.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective h.leviProjection h.surjective_leviProjection) :=
  rfl

/-- Evaluation of `LeviDecomposition.quotientUnipotentMulEquiv` on the coset of $g \in G$. -/
@[simp, grind =]
lemma quotientUnipotentMulEquiv_mk (h : LeviDecomposition L U) [U.Normal] (g : G) :
    h.quotientUnipotentMulEquiv (QuotientGroup.mk g) = h.leviFactor g :=
  rfl

/-- Evaluation of the inverse of `LeviDecomposition.quotientUnipotentMulEquiv` on $l \in L$. -/
@[simp, grind =]
lemma quotientUnipotentMulEquiv_symm_apply (h : LeviDecomposition L U) [U.Normal] (l : L) :
    h.quotientUnipotentMulEquiv.symm l = QuotientGroup.mk (l : G) := by
  apply h.quotientUnipotentMulEquiv.injective
  rw [MulEquiv.apply_symm_apply, quotientUnipotentMulEquiv_mk]
  ext
  exact (h.leviFactor_of_mem_levi l.property).symm

/-- Conjugation action homomorphism $L \to* \mathrm{MulAut}\, U$ induced by $U \triangleleft G$ in a
Levi decomposition $G = L \ltimes U$, sending $l \in L$ to $u \mapsto l u l^{-1}$. -/
def conjAutHom (h : LeviDecomposition L U) : L →* MulAut U where
  toFun l :=
    { toFun u := ⟨(l : G) * (u : G) * (l : G)⁻¹, h.normal_unipotent.conj_mem u.val u.property l.val⟩
      invFun u := ⟨(l : G)⁻¹ * (u : G) * (l : G), by
        simpa [mul_assoc] using h.normal_unipotent.conj_mem u.val u.property (l : G)⁻¹⟩
      left_inv u := by ext; group
      right_inv u := by ext; group
      map_mul' u₁ u₂ := by ext; simp [mul_assoc] }
  map_one' := by ext u; simp
  map_mul' l₁ l₂ := by ext u; simp [mul_assoc]

/-- Definitional unfolding of `LeviDecomposition.conjAutHom`. -/
lemma conjAutHom_def (h : LeviDecomposition L U) :
    h.conjAutHom =
      { toFun := fun l ↦
          { toFun := fun u ↦
              ⟨(l : G) * (u : G) * (l : G)⁻¹, h.normal_unipotent.conj_mem u.val u.property l.val⟩
            invFun := fun u ↦
              ⟨(l : G)⁻¹ * (u : G) * (l : G), by
                simpa [mul_assoc] using h.normal_unipotent.conj_mem u.val u.property (l : G)⁻¹⟩
            left_inv := fun u ↦ by ext; group
            right_inv := fun u ↦ by ext; group
            map_mul' := fun u₁ u₂ ↦ by ext; simp [mul_assoc] }
        map_one' := by ext u; simp
        map_mul' := fun l₁ l₂ ↦ by ext u; simp [mul_assoc] } :=
  rfl

/-- Coercion to $G$ of `LeviDecomposition.conjAutHom` applied to $l \in L$ and $u \in U$. -/
@[simp, grind =]
lemma coe_conjAutHom_apply (h : LeviDecomposition L U) (l : L) (u : U) :
    (h.conjAutHom l u : G) = (l : G) * (u : G) * (l : G)⁻¹ :=
  rfl

/-- `LeviDecomposition.conjAutHom` agrees with Mathlib's `Subgroup.normalizerMonoidHom` restricted
to $L$ when `[U.Normal]` is available. -/
lemma conjAutHom_eq_normalizerMonoidHom (h : LeviDecomposition L U) [U.Normal] :
    h.conjAutHom =
      U.normalizerMonoidHom.comp (Subgroup.inclusion (U.normalizer_eq_top ▸ le_top)) := by
  ext l u
  rfl

/-- Canonical multiplicative isomorphism $U \rtimes L \simeq* G$ between the external semidirect
product `SemidirectProduct U L h.conjAutHom` and $G$ sending $(u, l) \mapsto u l$ with inverse
$g \mapsto (l u l^{-1}, l)$ where $g = l u$. -/
noncomputable def semidirectProductMulEquiv (h : LeviDecomposition L U) :
    U ⋊[h.conjAutHom] L ≃* G where
  toFun p := (p.left : G) * (p.right : G)
  invFun g := ⟨h.conjAutHom (h.leviFactor g) (h.unipotentFactor g), h.leviFactor g⟩
  left_inv p := by
    let u' : U := h.conjAutHom p.right⁻¹ p.left
    have hp : (p.left : G) * (p.right : G) = (p.right : G) * (u' : G) := by
      simp only [u', coe_conjAutHom_apply, Subgroup.coe_inv]
      group
    have hl_eq : h.leviFactor ((p.left : G) * (p.right : G)) = p.right :=
      Subtype.ext (h.leviFactor_eq_of_mul_eq p.right.property u'.property hp)
    have hu_eq : h.unipotentFactor ((p.left : G) * (p.right : G)) = u' :=
      Subtype.ext (h.unipotentFactor_eq_of_mul_eq p.right.property u'.property hp)
    ext
    · simp only [hl_eq, hu_eq, u', coe_conjAutHom_apply, Subgroup.coe_inv]
      group
    · exact congr_arg Subtype.val hl_eq
  right_inv g := by
    simp only [coe_conjAutHom_apply]
    calc
      (h.leviFactor g : G) * (h.unipotentFactor g : G) * (h.leviFactor g : G)⁻¹ *
          (h.leviFactor g : G) =
          (h.leviFactor g : G) * (h.unipotentFactor g : G) := by group
      _ = g := h.mul_leviFactor_unipotentFactor g
  map_mul' p₁ p₂ := by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul,
      coe_conjAutHom_apply]
    group

/-- Definitional unfolding of `LeviDecomposition.semidirectProductMulEquiv`. -/
lemma semidirectProductMulEquiv_def (h : LeviDecomposition L U) :
    h.semidirectProductMulEquiv =
      { toFun := fun p ↦ (p.left : G) * (p.right : G)
        invFun := fun g ↦ ⟨h.conjAutHom (h.leviFactor g) (h.unipotentFactor g), h.leviFactor g⟩
        left_inv := fun p ↦ by
          let u' : U := h.conjAutHom p.right⁻¹ p.left
          have hp : (p.left : G) * (p.right : G) = (p.right : G) * (u' : G) := by
            simp only [u', coe_conjAutHom_apply, Subgroup.coe_inv]
            group
          have hl_eq : h.leviFactor ((p.left : G) * (p.right : G)) = p.right :=
            Subtype.ext (h.leviFactor_eq_of_mul_eq p.right.property u'.property hp)
          have hu_eq : h.unipotentFactor ((p.left : G) * (p.right : G)) = u' :=
            Subtype.ext (h.unipotentFactor_eq_of_mul_eq p.right.property u'.property hp)
          ext
          · simp only [hl_eq, hu_eq, u', coe_conjAutHom_apply, Subgroup.coe_inv]
            group
          · exact congr_arg Subtype.val hl_eq
        right_inv := fun g ↦ by
          simp only [coe_conjAutHom_apply]
          calc
            (h.leviFactor g : G) * (h.unipotentFactor g : G) * (h.leviFactor g : G)⁻¹ *
                (h.leviFactor g : G) =
                (h.leviFactor g : G) * (h.unipotentFactor g : G) := by group
            _ = g := h.mul_leviFactor_unipotentFactor g
        map_mul' := fun p₁ p₂ ↦ by
          simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul,
            coe_conjAutHom_apply]
          group } :=
  rfl

/-- Evaluation of `LeviDecomposition.semidirectProductMulEquiv` on $(u, l) \in U \rtimes L$. -/
@[simp, grind =]
lemma semidirectProductMulEquiv_apply (h : LeviDecomposition L U) (p : U ⋊[h.conjAutHom] L) :
    h.semidirectProductMulEquiv p = (p.left : G) * (p.right : G) :=
  rfl

/-- Right component of the inverse of `LeviDecomposition.semidirectProductMulEquiv` on $g \in G$. -/
@[simp, grind =]
lemma semidirectProductMulEquiv_symm_right (h : LeviDecomposition L U) (g : G) :
    (h.semidirectProductMulEquiv.symm g).right = h.leviFactor g :=
  rfl

/-- Left component of the inverse of `LeviDecomposition.semidirectProductMulEquiv` on $g \in G$. -/
@[simp, grind =]
lemma semidirectProductMulEquiv_symm_left (h : LeviDecomposition L U) (g : G) :
    (h.semidirectProductMulEquiv.symm g).left =
      h.conjAutHom (h.leviFactor g) (h.unipotentFactor g) :=
  rfl

/-- Compatibility between `LeviDecomposition.semidirectProductMulEquiv` and Mathlib's
`SemidirectProduct.mulEquivSubgroup` on pairs $(u, l) \in U \times L$. -/
lemma mulEquivSubgroup_apply_eq (h : LeviDecomposition L U) [U.Normal] (u : U) (l : L) :
    SemidirectProduct.mulEquivSubgroup h.isComplement'.symm ⟨u, l⟩ =
      h.semidirectProductMulEquiv ⟨u, l⟩ :=
  rfl

/-- If $G = L \ltimes U$ is a Levi decomposition such that $U \le G^+$ and every map
$u \in \mathcal{U}$ projects via $\pi_L \circ u$ into $\mathcal{U}$, then $G^+ = L^+ \sqcup U$. -/
theorem unipotentGeneratedSubgroup_top_eq_sup (h : LeviDecomposition L U) [AddZeroClass k]
    {𝒰 : Set (k → G)} (hU : U ≤ unipotentGeneratedSubgroup 𝒰 ⊤)
    (hproj : ∀ u ∈ 𝒰, (fun t ↦ (h.leviProjection (u t) : G)) ∈ 𝒰) :
    unipotentGeneratedSubgroup 𝒰 ⊤ = unipotentGeneratedSubgroup 𝒰 L ⊔ U := by
  refine le_antisymm ?_ (sup_le (unipotentGeneratedSubgroup_mono le_top) hU)
  rw [unipotentGeneratedSubgroup_le_iff]
  rintro u hu hu_one _ t
  set uL : k → G := fun s ↦ (h.leviProjection (u s) : G)
  have huL_mem : uL ∈ 𝒰 := hproj u hu
  have huL_one : IsOneParameterSubgroup uL := hu_one.comp_hom (L.subtype.comp h.leviProjection)
  have huL_range : Set.range uL ⊆ (L : Set G) := by
    rintro _ ⟨s, rfl⟩
    exact (h.leviProjection (u s)).property
  have hl_mem : (h.leviProjection (u t) : G) ∈ unipotentGeneratedSubgroup 𝒰 L :=
    mem_unipotentGeneratedSubgroup_of_mem_range huL_mem huL_one huL_range t
  rw [h.coe_leviProjection_apply] at hl_mem
  have hu_eq : u t = (h.leviFactor (u t) : G) * (h.unipotentFactor (u t) : G) :=
    (h.mul_leviFactor_unipotentFactor (u t)).symm
  rw [hu_eq]
  exact Subgroup.mul_mem_sup hl_mem (h.unipotentFactor (u t)).property

/-- For any subgroup $H \le L$ and $g \in H \sqcup U$, the Levi projection $\pi_L(g)$ lies in
$H$. -/
lemma leviProjection_mem_of_mem_sup (h : LeviDecomposition L U) {H : Subgroup G} (hH : H ≤ L)
    {g : G} (hg : g ∈ H ⊔ U) :
    (h.leviProjection g : G) ∈ H := by
  have hle : H ⊔ U ≤ H.comap (L.subtype.comp h.leviProjection) := by
    refine sup_le (fun x hx ↦ ?_) (fun u hu ↦ ?_)
    · rw [Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype,
        h.coe_leviProjection_apply, h.leviFactor_of_mem_levi (hH hx)]
      exact hx
    · rw [Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype,
        h.coe_leviProjection_apply, h.leviFactor_of_mem_unipotent hu, OneMemClass.coe_one]
      exact H.one_mem
  exact hle hg

/-- For any subgroup $H \le L$, $(H \sqcup U) \cap L = H$. -/
lemma sup_unipotent_inf_levi_eq (h : LeviDecomposition L U) {H : Subgroup G} (hH : H ≤ L) :
    (H ⊔ U) ⊓ L = H := by
  refine le_antisymm (fun l ⟨hl_sup, hl_L⟩ ↦ ?_) (le_inf le_sup_left hH)
  have hproj := h.leviProjection_mem_of_mem_sup hH hl_sup
  rwa [h.coe_leviProjection_apply, h.leviFactor_of_mem_levi hl_L] at hproj

/-- Let $G = L \ltimes U$ be a Levi decomposition with $U \le G^+$, suppose every map
$u \in \mathcal{U}$ projects via $\pi_L \circ u$ into $\mathcal{U}$, and let $L' \le L$ be a
subgroup containing $L^+$ ($L^+ \le L'$). Then $G = G^+$ if and only if $L' = L$ and $L = L^+$. -/
theorem isGeneratedByUnipotentOneParameterSubgroups_top_iff (h : LeviDecomposition L U)
    [AddZeroClass k] {𝒰 : Set (k → G)} (hU : U ≤ unipotentGeneratedSubgroup 𝒰 ⊤)
    (hproj : ∀ u ∈ 𝒰, (fun t ↦ (h.leviProjection (u t) : G)) ∈ 𝒰)
    {L' : Subgroup G} (hL'_le : L' ≤ L) (hL_plus : unipotentGeneratedSubgroup 𝒰 L ≤ L') :
    IsGeneratedByUnipotentOneParameterSubgroups 𝒰 (⊤ : Subgroup G) ↔
      L' = L ∧ IsGeneratedByUnipotentOneParameterSubgroups 𝒰 L := by
  simp only [isGeneratedByUnipotentOneParameterSubgroups_iff,
    h.unipotentGeneratedSubgroup_top_eq_sup hU hproj]
  constructor
  · intro htop
    have hL_eq : unipotentGeneratedSubgroup 𝒰 L = L := by
      rw [← h.sup_unipotent_inf_levi_eq (unipotentGeneratedSubgroup_le 𝒰 L), htop, top_inf_eq]
    exact ⟨le_antisymm hL'_le (hL_eq ▸ hL_plus), hL_eq⟩
  · rintro ⟨_, hL⟩
    rw [hL, h.sup_eq_top]

/-- Let $G = L \ltimes U$ be a Levi decomposition with $U \le G^+$, suppose every map
$u \in \mathcal{U}$ projects via $\pi_L \circ u$ into $\mathcal{U}$, and let $L' \le L$ be a
subgroup containing $L^+$. If $G$ is generated by its unipotent one-parameter subgroups, then
$L' \sqcup U = \top$. -/
theorem derived_sup_unipotent_eq_top_of_unipotentGenerated (h : LeviDecomposition L U)
    [AddZeroClass k] {𝒰 : Set (k → G)} (hU : U ≤ unipotentGeneratedSubgroup 𝒰 ⊤)
    (hproj : ∀ u ∈ 𝒰, (fun t ↦ (h.leviProjection (u t) : G)) ∈ 𝒰)
    {L' : Subgroup G} (hL'_le : L' ≤ L) (hL_plus : unipotentGeneratedSubgroup 𝒰 L ≤ L')
    (hG : IsGeneratedByUnipotentOneParameterSubgroups 𝒰 (⊤ : Subgroup G)) :
    L' ⊔ U = ⊤ := by
  have hL' : L' = L :=
    ((h.isGeneratedByUnipotentOneParameterSubgroups_top_iff hU hproj hL'_le hL_plus).mp hG).1
  rw [hL', h.sup_eq_top]

end LeviDecomposition

/-- On any nontrivial group $G$, the pair $(\top, \top)$ does not form a Levi decomposition of
$G$. -/
theorem not_leviDecomposition_top [Nontrivial G] :
    ¬ LeviDecomposition (⊤ : Subgroup G) ⊤ := by
  intro h
  have hbot := h.inf_eq_bot
  rw [top_inf_eq] at hbot
  exact top_ne_bot hbot

end LeviDecompositionAndUnipotentGeneration

section ExternalSemidirectBridge

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

/-- For any Mathlib external semidirect product `N ⋊[φ] H`, the canonical subgroup pair
`(SemidirectProduct.inr.range, SemidirectProduct.inl.range)` forms a `LeviDecomposition`. -/
theorem SemidirectProduct.leviDecomposition_range_inr_range_inl :
    LeviDecomposition (SemidirectProduct.inr (φ := φ)).range
      (SemidirectProduct.inl (φ := φ)).range := by
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact MonoidHom.normal_ker _
  · rw [eq_bot_iff]
    rintro x ⟨⟨h, hh⟩, ⟨n, hn⟩⟩
    rw [Subgroup.mem_bot]
    have hleft : x.left = 1 := by simpa using congr_arg SemidirectProduct.left hh.symm
    have hright : x.right = 1 := by simpa using congr_arg SemidirectProduct.right hn.symm
    exact SemidirectProduct.ext hleft hright
  · refine ⟨SemidirectProduct.inr x.right, ⟨x.right, rfl⟩,
      SemidirectProduct.inl ((φ x.right)⁻¹ x.left), ⟨(φ x.right)⁻¹ x.left, rfl⟩, ?_⟩
    ext <;> simp

end ExternalSemidirectBridge
