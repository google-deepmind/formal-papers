module

public import PaperLib.GroupTheory.FiniteSimpleGroup.ArcTransitiveGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Permutation Isomorphism, Vertex-Stabilizer Local Actions, and Locally-$L$ Graphs

Foundational theory of induced permutation groups, permutation isomorphisms between subgroups of
symmetric groups, local actions $G_v^{\Gamma(v)}$ of graph automorphism groups on vertex
neighborhoods, and locally-$L$ graph-group pairs $(\Gamma, G)$.

## Main declarations

- **Induced permutation groups**:
  `MulAction.inducedPermGroup`, `MulAction.toInducedPermGroup`,
  `MulAction.inducedPermGroupMulEquivOfFaithful`, `MulAction.natCard_inducedPermGroup_dvd`,
  `MulAction.natCard_inducedPermGroup_le`, `MulAction.inducedPermGroup_subgroup_perm`,
  `MulAction.isPretransitive_inducedPermGroup_iff`,
  `MulAction.isPreprimitive_inducedPermGroup_iff`.
- **Permutation isomorphism**:
  `Equiv.Perm.PermIso` (`refl`, `symm`, `trans`, `toMulEquiv`, `equiv_smul`, `ofMulEquiv`,
  `inducedPermGroupOfSurjective`), `Equiv.Perm.IsPermIso` (`refl`, `symm`, `trans`),
  `Equiv.Perm.isPermIso_iff_exists_mulEquiv`,
  `Equiv.Perm.isPermIso_inducedPermGroup_of_surjective`,
  `Equiv.Perm.IsPermIso.natCard_domain_eq`, `Equiv.Perm.IsPermIso.fintypeCard_domain_eq`,
  `Equiv.Perm.IsPermIso.natCard_eq`, `Equiv.Perm.IsPermIso.isPretransitive_iff`,
  `Equiv.Perm.IsPermIso.isPreprimitive_iff`.
- **Stabilizer cardinalities & local actions on graphs**:
  `MulAction.stabilizerMulEquivOfSmul`, `MulAction.natCard_stabilizer_eq_of_smul`,
  `MulAction.natCard_stabilizer_eq_of_isPretransitive`,
  `SimpleGraph.instMulActionIsoDart`, `SimpleGraph.instMulActionStabilizerNeighborSet`,
  `SimpleGraph.localPermGroup`, `SimpleGraph.localPermGroupPermIsoOfSmul`,
  `SimpleGraph.isPermIso_localPermGroup_of_isPretransitive`,
  `SimpleGraph.Iso.stabilizerMulEquiv`, `SimpleGraph.Iso.natCard_stabilizer_map_autCongr`,
  `SimpleGraph.Iso.localPermGroupPermIso`.
- **Locally-$L$ pairs & arc-transitivity**:
  `SimpleGraph.IsLocallyPerm`, `SimpleGraph.isLocallyPerm_iff_exists`,
  `SimpleGraph.IsLocallyPerm.congr_permIso`, `SimpleGraph.Iso.isLocallyPerm_map_autCongr_iff`,
  `SimpleGraph.IsLocallyPerm.natCard_neighborSet_eq`,
  `SimpleGraph.IsLocallyPerm.isRegularOfDegree`,
  `SimpleGraph.IsLocallyPerm.isPretransitive_dart_iff`,
  `SimpleGraph.IsLocallyPerm.isGroupSArcTransitive_one_iff`.

## References

* Đorđe Mitrović, Gabriel Verret, *On transitive permutation groups with exponential graph
  growth*, arXiv:2508.12588 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Induced Permutation Groups and Point-Stabilizer Conjugacy -/

namespace MulAction

section InducedPermGroup

variable (G α : Type*) [Group G] [MulAction G α]

/-- The permutation group $G^\alpha \le \mathrm{Perm}(\alpha)$ induced by a group action of $G$ on
$\alpha$, defined as the range of `MulAction.toPermHom G α`. -/
def inducedPermGroup : Subgroup (Equiv.Perm α) :=
  (toPermHom G α).range

/-- Definitional expansion of `MulAction.inducedPermGroup`. -/
lemma inducedPermGroup_def : inducedPermGroup G α = (toPermHom G α).range :=
  rfl

/-- Canonical surjective homomorphism $G \to^* G^\alpha$ onto the induced permutation group. -/
def toInducedPermGroup : G →* inducedPermGroup G α :=
  (toPermHom G α).rangeRestrict

variable {G α}

/-- Membership characterization for `MulAction.inducedPermGroup`. -/
@[simp, grind =]
lemma mem_inducedPermGroup_iff {σ : Equiv.Perm α} :
    σ ∈ inducedPermGroup G α ↔ ∃ g : G, toPerm g = σ :=
  Iff.rfl

/-- Underlying permutation of `toInducedPermGroup G α g`. -/
@[simp, grind =]
lemma coe_toInducedPermGroup_apply (g : G) :
    ((toInducedPermGroup G α g : inducedPermGroup G α) : Equiv.Perm α) = toPerm g :=
  rfl

/-- Pointwise action formula for `toInducedPermGroup`. -/
@[simp, grind =]
lemma toInducedPermGroup_smul (g : G) (x : α) :
    toInducedPermGroup G α g • x = g • x :=
  rfl

end InducedPermGroup

/-- Surjectivity of `MulAction.toInducedPermGroup`. -/
theorem toInducedPermGroup_surjective (G α : Type*) [Group G] [MulAction G α] :
    Function.Surjective (toInducedPermGroup G α) :=
  (toPermHom G α).rangeRestrict_surjective

/-- Kernel of `MulAction.toInducedPermGroup` agrees with the kernel of `MulAction.toPermHom`. -/
@[simp]
lemma ker_toInducedPermGroup (G α : Type*) [Group G] [MulAction G α] :
    (toInducedPermGroup G α).ker = (toPermHom G α).ker :=
  (toPermHom G α).ker_rangeRestrict

/-- When $G$ acts faithfully on $\alpha$, `toInducedPermGroup` upgrades to a group isomorphism
$G \simeq^* G^\alpha$. -/
noncomputable def inducedPermGroupMulEquivOfFaithful (G α : Type*) [Group G] [MulAction G α]
    [FaithfulSMul G α] : G ≃* inducedPermGroup G α :=
  MulEquiv.ofBijective (toInducedPermGroup G α)
    ⟨fun _ _ h ↦ toPerm_injective (congrArg Subtype.val h), toInducedPermGroup_surjective G α⟩

/-- Cardinality of the induced permutation group divides the cardinality of $G$. -/
theorem natCard_inducedPermGroup_dvd (G α : Type*) [Group G] [MulAction G α] :
    Nat.card (inducedPermGroup G α) ∣ Nat.card G := by
  rw [inducedPermGroup_def,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (toPermHom G α)).symm.toEquiv]
  exact ⟨Nat.card (toPermHom G α).ker,
    Subgroup.card_eq_card_quotient_mul_card_subgroup (toPermHom G α).ker⟩

/-- For a finite acting group $G$, $|G^\alpha| \le |G|$. -/
theorem natCard_inducedPermGroup_le (G α : Type*) [Group G] [Finite G] [MulAction G α] :
    Nat.card (inducedPermGroup G α) ≤ Nat.card G :=
  Nat.le_of_dvd Nat.card_pos (natCard_inducedPermGroup_dvd G α)

/-- For any subgroup $L \le \mathrm{Perm}(\Omega)$, its induced permutation group on $\Omega$ is
$L$ itself. -/
@[simp]
theorem inducedPermGroup_subgroup_perm {Ω : Type*} (L : Subgroup (Equiv.Perm Ω)) :
    inducedPermGroup L Ω = L := by
  ext σ
  simp only [mem_inducedPermGroup_iff, Subtype.exists]
  refine ⟨?_, fun hσ ↦ ⟨σ, hσ, Equiv.ext fun _ ↦ rfl⟩⟩
  rintro ⟨τ, hτ, rfl⟩
  convert hτ
  ext x
  rfl

/-- An action of $G$ on $\alpha$ is pretransitive if and only if its induced permutation group is
pretransitive on $\alpha$. -/
@[simp]
theorem isPretransitive_inducedPermGroup_iff (G α : Type*) [Group G] [MulAction G α] :
    IsPretransitive (inducedPermGroup G α) α ↔ IsPretransitive G α :=
  isPretransitive_range_toPermHom_iff G α

/-- An action of $G$ on $\alpha$ is preprimitive if and only if its induced permutation group is
preprimitive on $\alpha$. -/
@[simp]
theorem isPreprimitive_inducedPermGroup_iff (G α : Type*) [Group G] [MulAction G α] :
    IsPreprimitive (inducedPermGroup G α) α ↔ IsPreprimitive G α :=
  isPreprimitive_range_toPermHom_iff G α

/-- Conjugation isomorphism $G_u \simeq^* G_v$ between point stabilizers when $g \cdot u = v$. -/
def stabilizerMulEquivOfSmul {G α : Type*} [Group G] [MulAction G α] {g : G} {u v : α}
    (h : g • u = v) : stabilizer G u ≃* stabilizer G v where
  toFun s := ⟨g * s.val * g⁻¹, by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, ← h, inv_smul_smul, mem_stabilizer_iff.mp
        s.property]⟩
  invFun t := ⟨g⁻¹ * t.val * g, by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, h, mem_stabilizer_iff.mp t.property,
        inv_smul_eq_iff, h]⟩
  left_inv s := Subtype.ext (by group)
  right_inv t := Subtype.ext (by group)
  map_mul' s₁ s₂ := Subtype.ext (by simp [mul_assoc])

/-- Underlying group element of `stabilizerMulEquivOfSmul h s`. -/
@[simp, grind =]
lemma coe_stabilizerMulEquivOfSmul_apply {G α : Type*} [Group G] [MulAction G α] {g : G} {u v : α}
    (h : g • u = v) (s : stabilizer G u) :
    (stabilizerMulEquivOfSmul h s : G) = g * s.val * g⁻¹ :=
  rfl

/-- Point stabilizers in the same orbit have equal `Nat.card`. -/
theorem natCard_stabilizer_eq_of_smul {G α : Type*} [Group G] [MulAction G α] {g : G} {u v : α}
    (h : g • u = v) : Nat.card (stabilizer G u) = Nat.card (stabilizer G v) :=
  Nat.card_congr (stabilizerMulEquivOfSmul h).toEquiv

/-- In a pretransitive group action, all point stabilizers have equal `Nat.card`. -/
theorem natCard_stabilizer_eq_of_isPretransitive {G α : Type*} [Group G] [MulAction G α]
    [IsPretransitive G α] (u v : α) :
    Nat.card (stabilizer G u) = Nat.card (stabilizer G v) :=
  let ⟨_, hg⟩ := exists_smul_eq G u v
  natCard_stabilizer_eq_of_smul hg

end MulAction

/-! ### 2. Permutation Isomorphism of Permutation Subgroups -/

namespace Equiv.Perm

section PermIso

variable {α β γ : Type*}

/-- A **permutation isomorphism** from $L_1 \le \mathrm{Perm}(\alpha)$ to
$L_2 \le \mathrm{Perm}(\beta)$ is a bijection $e : \alpha \simeq \beta$ transporting $L_1$ onto
$L_2$ under conjugation `e.permCongrHom`. -/
@[ext]
structure PermIso (L₁ : Subgroup (Equiv.Perm α)) (L₂ : Subgroup (Equiv.Perm β)) where
  /-- Underlying bijection between the permutation domains. -/
  equiv : α ≃ β
  /-- Transport of `L₁` along `equiv.permCongrHom` equals `L₂`. -/
  map_eq : L₁.map equiv.permCongrHom.toMonoidHom = L₂

namespace PermIso

variable {L₁ : Subgroup (Equiv.Perm α)} {L₂ : Subgroup (Equiv.Perm β)}
  {L₃ : Subgroup (Equiv.Perm γ)}

/-- Identity permutation isomorphism on $L \le \mathrm{Perm}(\alpha)$. -/
protected def refl (L : Subgroup (Equiv.Perm α)) : PermIso L L where
  equiv := Equiv.refl α
  map_eq := by
    ext σ
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe]
    refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun hσ ↦ ⟨σ, hσ, Equiv.ext fun _ ↦ rfl⟩⟩
    convert hx
    ext a
    exact (DFunLike.congr_fun h a).symm

/-- Underlying equivalence of `PermIso.refl`. -/
@[simp, grind =]
lemma refl_equiv (L : Subgroup (Equiv.Perm α)) : (PermIso.refl L).equiv = Equiv.refl α :=
  rfl

/-- Inverse permutation isomorphism $L_2 \to L_1$. -/
protected def symm (e : PermIso L₁ L₂) : PermIso L₂ L₁ where
  equiv := e.equiv.symm
  map_eq := by
    obtain ⟨eqv, hmap⟩ := e
    dsimp only
    rw [← hmap, Subgroup.map_map]
    have hcomp : eqv.symm.permCongrHom.toMonoidHom.comp eqv.permCongrHom.toMonoidHom =
        MonoidHom.id (Equiv.Perm α) := by
      ext σ x
      simp [Equiv.permCongrHom_coe]
    rw [hcomp, Subgroup.map_id]

/-- Underlying equivalence of `PermIso.symm`. -/
@[simp, grind =]
lemma symm_equiv (e : PermIso L₁ L₂) : e.symm.equiv = e.equiv.symm :=
  rfl

/-- Double inverse of a `PermIso`. -/
@[simp]
lemma symm_symm (e : PermIso L₁ L₂) : e.symm.symm = e :=
  PermIso.ext rfl

/-- Composition of permutation isomorphisms $L_1 \to L_2 \to L_3$. -/
protected def trans (e₁ : PermIso L₁ L₂) (e₂ : PermIso L₂ L₃) : PermIso L₁ L₃ where
  equiv := e₁.equiv.trans e₂.equiv
  map_eq := by
    obtain ⟨eq₁, hm₁⟩ := e₁
    obtain ⟨eq₂, hm₂⟩ := e₂
    dsimp only
    rw [← hm₂, ← hm₁, Subgroup.map_map]
    congr 1

/-- Underlying equivalence of `PermIso.trans`. -/
@[simp, grind =]
lemma trans_equiv (e₁ : PermIso L₁ L₂) (e₂ : PermIso L₂ L₃) :
    (e₁.trans e₂).equiv = e₁.equiv.trans e₂.equiv :=
  rfl

/-- Induced group isomorphism $L_1 \simeq^* L_2$ associated with a permutation isomorphism. -/
def toMulEquiv (e : PermIso L₁ L₂) : L₁ ≃* L₂ :=
  (e.equiv.permCongrHom.subgroupMap L₁).trans (MulEquiv.subgroupCongr e.map_eq)

/-- Underlying permutation of `e.toMulEquiv g`. -/
@[simp, grind =]
lemma coe_toMulEquiv_apply (e : PermIso L₁ L₂) (g : L₁) :
    (e.toMulEquiv g : Equiv.Perm β) = e.equiv.permCongr g.val :=
  rfl

/-- Inverse of `e.toMulEquiv` agrees with `e.symm.toMulEquiv`. -/
@[simp]
lemma toMulEquiv_symm (e : PermIso L₁ L₂) : e.toMulEquiv.symm = e.symm.toMulEquiv := by
  ext h x
  apply e.equiv.injective
  have h1 : (e.toMulEquiv (e.toMulEquiv.symm h) : Equiv.Perm β) = h.val :=
    congrArg Subtype.val (e.toMulEquiv.apply_symm_apply h)
  have h2 : e.equiv.permCongr (e.toMulEquiv.symm h).val (e.equiv x) = h.val (e.equiv x) := by
    rw [← coe_toMulEquiv_apply, h1]
  simpa [Equiv.permCongr_apply] using h2

/-- Equivariance of `e.equiv` with respect to `e.toMulEquiv`:
$e(g \cdot x) = \varphi(g) \cdot e(x)$. -/
@[simp, grind =]
theorem equiv_smul (e : PermIso L₁ L₂) (g : L₁) (x : α) :
    e.equiv (g • x) = e.toMulEquiv g • e.equiv x := by
  change e.equiv (g.val x) = (e.toMulEquiv g : Equiv.Perm β) (e.equiv x)
  simp

/-- Construct a `PermIso` from a bijection $e : \alpha \simeq \beta$, a group isomorphism
$\varphi : L_1 \simeq^* L_2$, and equivariance $e(g \cdot x) = \varphi(g) \cdot e(x)$. -/
def ofMulEquiv (e : α ≃ β) (φ : L₁ ≃* L₂)
    (heq : ∀ (g : L₁) (x : α), e (g • x) = φ g • e x) : PermIso L₁ L₂ where
  equiv := e
  map_eq := by
    have hperm : ∀ g : L₁, e.permCongrHom g.val = (φ g).val := fun g ↦ by
      ext y
      change e (g • e.symm y) = (φ g).val y
      exact (heq g (e.symm y)).trans (by
        change (φ g).val (e (e.symm y)) = (φ g).val y
        rw [e.apply_symm_apply])
    ext τ
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    refine ⟨?_, fun hτ ↦ ?_⟩
    · rintro ⟨σ, hσ, rfl⟩
      rw [hperm ⟨σ, hσ⟩]
      exact (φ ⟨σ, hσ⟩).property
    · refine ⟨(φ.symm ⟨τ, hτ⟩).val, (φ.symm ⟨τ, hτ⟩).property, ?_⟩
      rw [hperm (φ.symm ⟨τ, hτ⟩), φ.apply_symm_apply]

/-- Underlying equivalence of `PermIso.ofMulEquiv`. -/
@[simp, grind =]
lemma ofMulEquiv_equiv (e : α ≃ β) (φ : L₁ ≃* L₂)
    (heq : ∀ (g : L₁) (x : α), e (g • x) = φ g • e x) :
    (ofMulEquiv e φ heq).equiv = e :=
  rfl

/-- Construct a `PermIso` between induced permutation groups $G^\alpha$ and $H^\beta$ from a
bijection $e : \alpha \simeq \beta$ and a surjective map $\psi : G \to H$ intertwining the two
actions ($e(g \cdot x) = \psi(g) \cdot e(x)$). -/
def inducedPermGroupOfSurjective {G H : Type*} [Group G] [MulAction G α] [Group H]
    [MulAction H β] (e : α ≃ β) {ψ : G → H} (hψ : Function.Surjective ψ)
    (heq : ∀ (g : G) (x : α), e (g • x) = ψ g • e x) :
    PermIso (MulAction.inducedPermGroup G α) (MulAction.inducedPermGroup H β) where
  equiv := e
  map_eq := by
    have hperm : ∀ g : G, e.permCongrHom (MulAction.toPerm g) = MulAction.toPerm (ψ g) := fun g ↦ by
      ext y
      simpa only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, MulAction.toPerm_apply,
        e.apply_symm_apply] using heq g (e.symm y)
    ext τ
    simp only [Subgroup.mem_map, MulAction.mem_inducedPermGroup_iff, MulEquiv.coe_toMonoidHom]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨ψ g, (hperm g).symm⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨g, rfl⟩ := hψ h
      exact ⟨MulAction.toPerm g, ⟨g, rfl⟩, hperm g⟩

/-- Underlying equivalence of `PermIso.inducedPermGroupOfSurjective`. -/
@[simp, grind =]
lemma inducedPermGroupOfSurjective_equiv {G H : Type*} [Group G] [MulAction G α] [Group H]
    [MulAction H β] (e : α ≃ β) {ψ : G → H} (hψ : Function.Surjective ψ)
    (heq : ∀ (g : G) (x : α), e (g • x) = ψ g • e x) :
    (inducedPermGroupOfSurjective e hψ heq).equiv = e :=
  rfl

/-- Permutation isomorphism preserves domain `Nat.card`. -/
theorem natCard_domain_eq (e : PermIso L₁ L₂) : Nat.card α = Nat.card β :=
  Nat.card_congr e.equiv

/-- Permutation isomorphism preserves domain `Fintype.card`. -/
theorem fintypeCard_domain_eq [Fintype α] [Fintype β] (e : PermIso L₁ L₂) :
    Fintype.card α = Fintype.card β :=
  Fintype.card_congr e.equiv

/-- Permutation isomorphism preserves group `Nat.card`. -/
theorem natCard_eq (e : PermIso L₁ L₂) : Nat.card L₁ = Nat.card L₂ :=
  Nat.card_congr e.toMulEquiv.toEquiv

/-- Permutation isomorphism preserves `MulAction.IsPretransitive`. -/
theorem isPretransitive_iff (e : PermIso L₁ L₂) :
    MulAction.IsPretransitive L₁ α ↔ MulAction.IsPretransitive L₂ β := by
  rw [← e.map_eq, Equiv.isPretransitive_map_permCongrHom_iff]

/-- Permutation isomorphism preserves `MulAction.IsPreprimitive`. -/
theorem isPreprimitive_iff (e : PermIso L₁ L₂) :
    MulAction.IsPreprimitive L₁ α ↔ MulAction.IsPreprimitive L₂ β := by
  rw [← e.map_eq, Equiv.isPreprimitive_map_permCongrHom_iff]

end PermIso

/-- Propositional **permutation isomorphism** between $L_1 \le \mathrm{Perm}(\alpha)$ and
$L_2 \le \mathrm{Perm}(\beta)$: existence of a bundled `PermIso L₁ L₂`. -/
def IsPermIso (L₁ : Subgroup (Equiv.Perm α)) (L₂ : Subgroup (Equiv.Perm β)) : Prop :=
  Nonempty (PermIso L₁ L₂)

/-- Definitional expansion of `Equiv.Perm.IsPermIso`. -/
lemma isPermIso_def (L₁ : Subgroup (Equiv.Perm α)) (L₂ : Subgroup (Equiv.Perm β)) :
    IsPermIso L₁ L₂ = Nonempty (PermIso L₁ L₂) :=
  rfl

/-- Characterization unfolding `Equiv.Perm.IsPermIso`. -/
@[simp, grind =]
lemma isPermIso_iff {L₁ : Subgroup (Equiv.Perm α)} {L₂ : Subgroup (Equiv.Perm β)} :
    IsPermIso L₁ L₂ ↔ Nonempty (PermIso L₁ L₂) :=
  Iff.rfl

/-- Reflexivity of `Equiv.Perm.IsPermIso`. -/
@[refl]
theorem IsPermIso.refl (L : Subgroup (Equiv.Perm α)) : IsPermIso L L :=
  ⟨PermIso.refl L⟩

/-- Symmetry of `Equiv.Perm.IsPermIso`. -/
@[symm]
theorem IsPermIso.symm {L₁ : Subgroup (Equiv.Perm α)} {L₂ : Subgroup (Equiv.Perm β)}
    (h : IsPermIso L₁ L₂) : IsPermIso L₂ L₁ :=
  h.map PermIso.symm

/-- Transitivity of `Equiv.Perm.IsPermIso`. -/
@[trans]
theorem IsPermIso.trans {L₁ : Subgroup (Equiv.Perm α)} {L₂ : Subgroup (Equiv.Perm β)}
    {L₃ : Subgroup (Equiv.Perm γ)} (h₁ : IsPermIso L₁ L₂) (h₂ : IsPermIso L₂ L₃) :
    IsPermIso L₁ L₃ :=
  Nonempty.map2 PermIso.trans h₁ h₂

/-- Equivariant-bijection characterization of permutation isomorphism: $L_1$ and $L_2$ are
permutation isomorphic if and only if there exist a bijection $e : \alpha \simeq \beta$ and a group
isomorphism $\varphi : L_1 \simeq^* L_2$ such that $e(g \cdot x) = \varphi(g) \cdot e(x)$ for all
$g \in L_1$ and $x \in \alpha$. -/
theorem isPermIso_iff_exists_mulEquiv {L₁ : Subgroup (Equiv.Perm α)}
    {L₂ : Subgroup (Equiv.Perm β)} :
    IsPermIso L₁ L₂ ↔
      ∃ (e : α ≃ β) (φ : L₁ ≃* L₂), ∀ (g : L₁) (x : α), e (g • x) = φ g • e x :=
  ⟨fun ⟨e⟩ ↦ ⟨e.equiv, e.toMulEquiv, e.equiv_smul⟩,
    fun ⟨e, φ, heq⟩ ↦ ⟨PermIso.ofMulEquiv e φ heq⟩⟩

/-- Two group actions intertwined by a bijection $e : \alpha \simeq \beta$ and a surjective map
$\psi : G \to H$ induce permutation-isomorphic permutation groups. -/
theorem isPermIso_inducedPermGroup_of_surjective {G H : Type*} [Group G] [MulAction G α]
    [Group H] [MulAction H β] (e : α ≃ β) {ψ : G → H} (hψ : Function.Surjective ψ)
    (heq : ∀ (g : G) (x : α), e (g • x) = ψ g • e x) :
    IsPermIso (MulAction.inducedPermGroup G α) (MulAction.inducedPermGroup H β) :=
  ⟨PermIso.inducedPermGroupOfSurjective e hψ heq⟩

/-- Permutation-isomorphic subgroups act on domains of equal `Nat.card`. -/
theorem IsPermIso.natCard_domain_eq {L₁ : Subgroup (Equiv.Perm α)} {L₂ : Subgroup (Equiv.Perm β)}
    (h : IsPermIso L₁ L₂) : Nat.card α = Nat.card β :=
  let ⟨e⟩ := h; e.natCard_domain_eq

/-- Permutation-isomorphic subgroups act on finite domains of equal `Fintype.card`. -/
theorem IsPermIso.fintypeCard_domain_eq [Fintype α] [Fintype β] {L₁ : Subgroup (Equiv.Perm α)}
    {L₂ : Subgroup (Equiv.Perm β)} (h : IsPermIso L₁ L₂) : Fintype.card α = Fintype.card β :=
  let ⟨e⟩ := h; e.fintypeCard_domain_eq

/-- Permutation-isomorphic subgroups have equal `Nat.card`. -/
theorem IsPermIso.natCard_eq {L₁ : Subgroup (Equiv.Perm α)} {L₂ : Subgroup (Equiv.Perm β)}
    (h : IsPermIso L₁ L₂) : Nat.card L₁ = Nat.card L₂ :=
  let ⟨e⟩ := h; e.natCard_eq

/-- Permutation isomorphism preserves `MulAction.IsPretransitive`. -/
theorem IsPermIso.isPretransitive_iff {L₁ : Subgroup (Equiv.Perm α)} {L₂ : Subgroup (Equiv.Perm β)}
    (h : IsPermIso L₁ L₂) : MulAction.IsPretransitive L₁ α ↔ MulAction.IsPretransitive L₂ β :=
  let ⟨e⟩ := h; e.isPretransitive_iff

/-- Permutation isomorphism preserves `MulAction.IsPreprimitive`. -/
theorem IsPermIso.isPreprimitive_iff {L₁ : Subgroup (Equiv.Perm α)} {L₂ : Subgroup (Equiv.Perm β)}
    (h : IsPermIso L₁ L₂) : MulAction.IsPreprimitive L₁ α ↔ MulAction.IsPreprimitive L₂ β :=
  let ⟨e⟩ := h; e.isPreprimitive_iff

end PermIso

end Equiv.Perm

/-! ### 3. Local Actions of Graph Automorphism Subgroups and Locally-$L$ Pairs -/

namespace SimpleGraph

section LocalAction

variable {V W Ω Ω' : Type*}

/-- Canonical left action of the graph automorphism group $\Gamma \simeq_g \Gamma$ on the darts
$\Gamma.\mathrm{Dart}$ via `SimpleGraph.Hom.mapDart`. -/
instance instMulActionIsoDart (Γ : SimpleGraph V) : MulAction (Γ ≃g Γ) Γ.Dart where
  smul φ d := φ.toHom.mapDart d
  one_smul _ := Dart.ext _ _ (Prod.ext rfl rfl)
  mul_smul _ _ _ := Dart.ext _ _ (Prod.ext rfl rfl)

/-- Canonical left action of the vertex stabilizer $G_v$ ($G \le (\Gamma \simeq_g \Gamma)$) on the
neighbor set $\Gamma.\mathrm{neighborSet}\, v$. -/
instance instMulActionStabilizerNeighborSet (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (v : V) :
    MulAction (MulAction.stabilizer G v) (Γ.neighborSet v) where
  smul g w := ⟨g.val.val w.val, by
    let φ : Γ ≃g Γ := g.val.val
    have hv : φ v = v := g.property
    have hadj : Γ.Adj (φ v) (φ w.val) := φ.map_adj_iff.mpr w.property
    rw [hv] at hadj
    exact hadj⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

variable {Γ : SimpleGraph V} {Γ' : SimpleGraph W}

/-- Tail vertex of a dart acted on by a graph automorphism. -/
@[simp, grind =]
lemma iso_smul_dart_fst (φ : Γ ≃g Γ) (d : Γ.Dart) : (φ • d).fst = φ d.fst :=
  rfl

/-- Head vertex of a dart acted on by a graph automorphism. -/
@[simp, grind =]
lemma iso_smul_dart_snd (φ : Γ ≃g Γ) (d : Γ.Dart) : (φ • d).snd = φ d.snd :=
  rfl

/-- Tail vertex of a dart acted on by an element of a subgroup $G \le (\Gamma \simeq_g \Gamma)$. -/
@[simp, grind =]
lemma subgroup_smul_dart_fst {G : Subgroup (Γ ≃g Γ)} (g : G) (d : Γ.Dart) :
    (g • d).fst = g.val d.fst :=
  rfl

/-- Head vertex of a dart acted on by an element of a subgroup $G \le (\Gamma \simeq_g \Gamma)$. -/
@[simp, grind =]
lemma subgroup_smul_dart_snd {G : Subgroup (Γ ≃g Γ)} (g : G) (d : Γ.Dart) :
    (g • d).snd = g.val d.snd :=
  rfl

/-- Reversal of a dart commutes with the automorphism action. -/
@[simp, grind =]
lemma iso_smul_dart_symm (φ : Γ ≃g Γ) (d : Γ.Dart) : φ • d.symm = (φ • d).symm :=
  rfl

/-- Reversal of a dart commutes with the subgroup action. -/
@[simp, grind =]
lemma subgroup_smul_dart_symm {G : Subgroup (Γ ≃g Γ)} (g : G) (d : Γ.Dart) :
    g • d.symm = (g • d).symm :=
  rfl

/-- Underlying vertex of `g • w` for `g : MulAction.stabilizer G v` and `w : Γ.neighborSet v`. -/
@[simp, grind =]
lemma coe_stabilizer_smul_neighborSet {G : Subgroup (Γ ≃g Γ)} {v : V}
    (g : MulAction.stabilizer G v) (w : Γ.neighborSet v) :
    ((g • w : Γ.neighborSet v) : V) = g.val.val w.val :=
  rfl

/-- The **local action** $G_v^{\Gamma(v)} \le \mathrm{Perm}(\Gamma(v))$ of an automorphism subgroup
$G \le (\Gamma \simeq_g \Gamma)$ at a vertex $v \in V$: the permutation group induced by the vertex
stabilizer $G_v$ on $\Gamma.\mathrm{neighborSet}\, v$. -/
def localPermGroup (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (v : V) :
    Subgroup (Equiv.Perm (Γ.neighborSet v)) :=
  MulAction.inducedPermGroup (MulAction.stabilizer G v) (Γ.neighborSet v)

/-- Definitional expansion of `SimpleGraph.localPermGroup`. -/
lemma localPermGroup_def (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (v : V) :
    Γ.localPermGroup G v =
      MulAction.inducedPermGroup (MulAction.stabilizer G v) (Γ.neighborSet v) :=
  rfl

/-- Membership characterization for `SimpleGraph.localPermGroup`. -/
@[simp, grind =]
lemma mem_localPermGroup_iff {G : Subgroup (Γ ≃g Γ)} {v : V}
    {σ : Equiv.Perm (Γ.neighborSet v)} :
    σ ∈ Γ.localPermGroup G v ↔
      ∃ g : MulAction.stabilizer G v, MulAction.toPerm g = σ :=
  Iff.rfl

/-- Equivalence $\Gamma(u) \simeq \Gamma(v)$ induced by $g \in G$ satisfying $g \cdot u = v$. -/
def neighborSetEquivOfSmul {G : Subgroup (Γ ≃g Γ)} {g : G} {u v : V} (h : g • u = v) :
    Γ.neighborSet u ≃ Γ.neighborSet v where
  toFun w := ⟨g.val w.val, by
    have hu : g.val u = v := h
    have hadj : Γ.Adj (g.val u) (g.val w.val) := g.val.map_adj_iff.mpr w.property
    rwa [Γ.mem_neighborSet, ← hu]⟩
  invFun w := ⟨g.val.symm w.val, by
    have hv : g.val.symm v = u := g.val.symm_apply_eq.mpr h.symm
    have hadj : Γ.Adj (g.val.symm v) (g.val.symm w.val) := g.val.symm.map_adj_iff.mpr w.property
    rwa [Γ.mem_neighborSet, ← hv]⟩
  left_inv w := Subtype.ext (g.val.symm_apply_apply w.val)
  right_inv w := Subtype.ext (g.val.apply_symm_apply w.val)

/-- Explicit permutation isomorphism $G_u^{\Gamma(u)} \simeq_{\mathrm{perm}} G_v^{\Gamma(v)}$
induced by an element $g \in G$ sending $u$ to $v$. -/
def localPermGroupPermIsoOfSmul {G : Subgroup (Γ ≃g Γ)} {g : G} {u v : V} (h : g • u = v) :
    Equiv.Perm.PermIso (Γ.localPermGroup G u) (Γ.localPermGroup G v) :=
  Equiv.Perm.PermIso.inducedPermGroupOfSurjective (neighborSetEquivOfSmul h)
    (MulAction.stabilizerMulEquivOfSmul h).surjective fun s w ↦ Subtype.ext <| by
      change g.val (s.val.val w.val) = (g.val * s.val.val * g.val⁻¹) (g.val w.val)
      simp only [RelIso.coe_mul, Function.comp_apply, RelIso.inv_apply_self]

/-- Underlying neighbor-set action of `localPermGroupPermIsoOfSmul`. -/
@[simp, grind =]
lemma coe_localPermGroupPermIsoOfSmul_equiv_apply {G : Subgroup (Γ ≃g Γ)} {g : G} {u v : V}
    (h : g • u = v) (w : Γ.neighborSet u) :
    ((localPermGroupPermIsoOfSmul h).equiv w : V) = g.val w.val :=
  rfl

/-- When $G \le (\Gamma \simeq_g \Gamma)$ acts pretransitively on $V$, the local actions
$G_u^{\Gamma(u)}$ and $G_v^{\Gamma(v)}$ at any two vertices are permutation isomorphic. -/
theorem isPermIso_localPermGroup_of_isPretransitive (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ))
    [MulAction.IsPretransitive G V] (u v : V) :
    Equiv.Perm.IsPermIso (Γ.localPermGroup G u) (Γ.localPermGroup G v) :=
  let ⟨_, hg⟩ := MulAction.exists_smul_eq G u v
  ⟨localPermGroupPermIsoOfSmul hg⟩

/-- Group isomorphism $G_v \simeq^* (G.\mathrm{map}\, e.\mathrm{autCongr})_{e(v)}$ of vertex
stabilizers along a graph isomorphism $e : \Gamma \simeq_g \Gamma'$. -/
def Iso.stabilizerMulEquiv (e : Γ ≃g Γ') (G : Subgroup (Γ ≃g Γ)) (v : V) :
    MulAction.stabilizer G v ≃* MulAction.stabilizer (G.map e.autCongr.toMonoidHom) (e v) where
  toFun s := ⟨⟨e.autCongr s.val.val, s.val.val, s.val.property, rfl⟩, by
    change e.autCongr s.val.val (e v) = e v
    have hv : s.val.val v = v := s.property
    simp [Iso.autCongr_apply, hv]⟩
  invFun t := ⟨⟨e.autCongr.symm t.val.val, by
      obtain ⟨φ, hφ, hEq⟩ := Subgroup.mem_map.mp t.val.property
      have hsymm : e.autCongr.symm t.val.val = φ := e.autCongr.symm_apply_eq.mpr hEq.symm
      rwa [hsymm]⟩, by
    change e.symm (t.val.val (e v)) = v
    have htv : t.val.val (e v) = e v := t.property
    rw [htv, e.symm_apply_apply]⟩
  left_inv s := Subtype.ext (Subtype.ext (e.autCongr.symm_apply_apply s.val.val))
  right_inv t := Subtype.ext (Subtype.ext (e.autCongr.apply_symm_apply t.val.val))
  map_mul' s₁ s₂ := Subtype.ext (Subtype.ext (map_mul e.autCongr s₁.val.val s₂.val.val))

/-- Stabilizer `Nat.card` is preserved under graph isomorphism `e : Γ ≃g Γ'`. -/
theorem Iso.natCard_stabilizer_map_autCongr (e : Γ ≃g Γ') (G : Subgroup (Γ ≃g Γ)) (v : V) :
    Nat.card (MulAction.stabilizer (G.map e.autCongr.toMonoidHom) (e v)) =
      Nat.card (MulAction.stabilizer G v) :=
  (Nat.card_congr (e.stabilizerMulEquiv G v).toEquiv).symm

/-- Explicit permutation isomorphism between local actions induced by a graph isomorphism
$e : \Gamma \simeq_g \Gamma'$. -/
def Iso.localPermGroupPermIso (e : Γ ≃g Γ') (G : Subgroup (Γ ≃g Γ)) (v : V) :
    Equiv.Perm.PermIso (Γ.localPermGroup G v)
      (Γ'.localPermGroup (G.map e.autCongr.toMonoidHom) (e v)) :=
  Equiv.Perm.PermIso.inducedPermGroupOfSurjective (e.mapNeighborSet v)
    (e.stabilizerMulEquiv G v).surjective fun s w ↦ Subtype.ext <| by
      change e (s.val.val w.val) = e.autCongr s.val.val (e w.val)
      simp [Iso.autCongr_apply]

/-- A graph-group pair $(\Gamma, G)$ is **locally-$L$** (for $L \le \mathrm{Perm}(\Omega)$) if
$\Gamma$ is connected, $G$ acts pretransitively on $V$, and for every vertex $v \in V$ the local
action $G_v^{\Gamma(v)}$ is permutation isomorphic to $L$. -/
def IsLocallyPerm (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (L : Subgroup (Equiv.Perm Ω)) :
    Prop :=
  Γ.Connected ∧ MulAction.IsPretransitive G V ∧
    ∀ v : V, Equiv.Perm.IsPermIso (Γ.localPermGroup G v) L

/-- Definitional expansion of `SimpleGraph.IsLocallyPerm`. -/
lemma isLocallyPerm_def (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ))
    (L : Subgroup (Equiv.Perm Ω)) :
    Γ.IsLocallyPerm G L =
      (Γ.Connected ∧ MulAction.IsPretransitive G V ∧
        ∀ v : V, Equiv.Perm.IsPermIso (Γ.localPermGroup G v) L) :=
  rfl

/-- Characterization unfolding `SimpleGraph.IsLocallyPerm`. -/
@[simp, grind =]
lemma isLocallyPerm_iff {G : Subgroup (Γ ≃g Γ)} {L : Subgroup (Equiv.Perm Ω)} :
    Γ.IsLocallyPerm G L ↔
      Γ.Connected ∧ MulAction.IsPretransitive G V ∧
        ∀ v : V, Equiv.Perm.IsPermIso (Γ.localPermGroup G v) L :=
  Iff.rfl

/-- Connectedness projection of `SimpleGraph.IsLocallyPerm`. -/
theorem IsLocallyPerm.connected {G : Subgroup (Γ ≃g Γ)} {L : Subgroup (Equiv.Perm Ω)}
    (h : Γ.IsLocallyPerm G L) : Γ.Connected :=
  h.1

/-- Vertex-transitivity projection of `SimpleGraph.IsLocallyPerm`. -/
theorem IsLocallyPerm.isPretransitive {G : Subgroup (Γ ≃g Γ)} {L : Subgroup (Equiv.Perm Ω)}
    (h : Γ.IsLocallyPerm G L) : MulAction.IsPretransitive G V :=
  h.2.1

/-- Local permutation isomorphism projection of `SimpleGraph.IsLocallyPerm`. -/
theorem IsLocallyPerm.isPermIso_localPermGroup {G : Subgroup (Γ ≃g Γ)}
    {L : Subgroup (Equiv.Perm Ω)} (h : Γ.IsLocallyPerm G L) (v : V) :
    Equiv.Perm.IsPermIso (Γ.localPermGroup G v) L :=
  h.2.2 v

/-- Because vertex-transitivity identifies local actions up to permutation isomorphism, checking
`IsLocallyPerm` at a single vertex suffices. -/
theorem isLocallyPerm_iff_exists {G : Subgroup (Γ ≃g Γ)} {L : Subgroup (Equiv.Perm Ω)} :
    Γ.IsLocallyPerm G L ↔
      Γ.Connected ∧ MulAction.IsPretransitive G V ∧
        ∃ v : V, Equiv.Perm.IsPermIso (Γ.localPermGroup G v) L := by
  refine ⟨fun ⟨hconn, htr, hall⟩ ↦ ⟨hconn, htr, let ⟨v₀⟩ := hconn.nonempty; ⟨v₀, hall v₀⟩⟩, ?_⟩
  rintro ⟨hconn, htr, ⟨v₀, hv₀⟩⟩
  refine ⟨hconn, htr, fun v ↦ ?_⟩
  exact (Γ.isPermIso_localPermGroup_of_isPretransitive G v v₀).trans hv₀

/-- Permutation-isomorphism invariance of `SimpleGraph.IsLocallyPerm` in the target group $L$. -/
theorem IsLocallyPerm.congr_permIso {G : Subgroup (Γ ≃g Γ)} {L₁ : Subgroup (Equiv.Perm Ω)}
    {L₂ : Subgroup (Equiv.Perm Ω')} (hL : Equiv.Perm.IsPermIso L₁ L₂) :
    Γ.IsLocallyPerm G L₁ ↔ Γ.IsLocallyPerm G L₂ :=
  ⟨fun ⟨hc, ht, hall⟩ ↦ ⟨hc, ht, fun v ↦ (hall v).trans hL⟩,
    fun ⟨hc, ht, hall⟩ ↦ ⟨hc, ht, fun v ↦ (hall v).trans hL.symm⟩⟩

private lemma connected_congr_iso (e : Γ ≃g Γ') : Γ.Connected ↔ Γ'.Connected := by
  refine ⟨fun h ↦ (connected_iff Γ').mpr ⟨fun w₁ w₂ ↦ ?_, h.nonempty.map e⟩,
    fun h ↦ (connected_iff Γ).mpr ⟨fun v₁ v₂ ↦ ?_, h.nonempty.map e.symm⟩⟩
  · obtain ⟨p⟩ := h.preconnected (e.symm w₁) (e.symm w₂)
    exact ⟨(p.map e.toHom).copy (e.apply_symm_apply w₁) (e.apply_symm_apply w₂)⟩
  · obtain ⟨p⟩ := h.preconnected (e v₁) (e v₂)
    exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply v₁) (e.symm_apply_apply v₂)⟩

/-- Graph-isomorphism invariance of `SimpleGraph.IsLocallyPerm` along `Iso.autCongr`. -/
theorem Iso.isLocallyPerm_map_autCongr_iff (e : Γ ≃g Γ') (G : Subgroup (Γ ≃g Γ))
    (L : Subgroup (Equiv.Perm Ω)) :
    Γ'.IsLocallyPerm (G.map e.autCongr.toMonoidHom) L ↔ Γ.IsLocallyPerm G L := by
  refine ⟨fun ⟨hc', ht', hall'⟩ ↦ ⟨(connected_congr_iso e).mpr hc', ⟨fun u v ↦ ?_⟩, fun v ↦ ?_⟩,
    fun ⟨hc, ht, hall⟩ ↦ ⟨(connected_congr_iso e).mp hc, ⟨fun w₁ w₂ ↦ ?_⟩, fun w ↦ ?_⟩⟩
  · obtain ⟨g', hg'⟩ := ht'.exists_smul_eq (e u) (e v)
    obtain ⟨φ, hφ, hEq⟩ := Subgroup.mem_map.mp g'.property
    refine ⟨⟨φ, hφ⟩, e.injective ?_⟩
    have h1 : g'.val (e u) = e v := hg'
    rw [← hEq, MulEquiv.coe_toMonoidHom, Iso.autCongr_apply, e.symm_apply_apply] at h1
    exact h1
  · exact Equiv.Perm.IsPermIso.trans ⟨e.localPermGroupPermIso G v⟩ (hall' (e v))
  · obtain ⟨g, hg⟩ := ht.exists_smul_eq (e.symm w₁) (e.symm w₂)
    refine ⟨⟨e.autCongr g.val, g.val, g.property, rfl⟩, ?_⟩
    have h1 : g.val (e.symm w₁) = e.symm w₂ := hg
    change e (g.val (e.symm w₁)) = w₂
    rw [h1, e.apply_symm_apply]
  · obtain ⟨v, rfl⟩ := e.surjective w
    exact Equiv.Perm.IsPermIso.trans ⟨(e.localPermGroupPermIso G v).symm⟩ (hall v)

/-- Every vertex neighborhood in a locally-$L$ graph has `Nat.card` equal to `Nat.card Ω`. -/
theorem IsLocallyPerm.natCard_neighborSet_eq {G : Subgroup (Γ ≃g Γ)}
    {L : Subgroup (Equiv.Perm Ω)} (h : Γ.IsLocallyPerm G L) (v : V) :
    Nat.card (Γ.neighborSet v) = Nat.card Ω :=
  (h.isPermIso_localPermGroup v).natCard_domain_eq

/-- Every locally finite locally-$L$ graph with finite permutation domain $\Omega$ is regular of
degree $|\Omega|$. -/
theorem IsLocallyPerm.isRegularOfDegree [Fintype Ω] [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)}
    {L : Subgroup (Equiv.Perm Ω)} (h : Γ.IsLocallyPerm G L) :
    Γ.IsRegularOfDegree (Fintype.card Ω) := fun v ↦ by
  rw [← Γ.card_neighborSet_eq_degree]
  exact (h.isPermIso_localPermGroup v).fintypeCard_domain_eq

/-- **Arc-transitivity characterization for locally-$L$ pairs**: if $(\Gamma, G)$ is locally-$L$,
then $G$ acts pretransitively on the darts $\Gamma.\mathrm{Dart}$ if and only if $L$ acts
pretransitively on $\Omega$. -/
theorem IsLocallyPerm.isPretransitive_dart_iff {G : Subgroup (Γ ≃g Γ)}
    {L : Subgroup (Equiv.Perm Ω)} (h : Γ.IsLocallyPerm G L) :
    MulAction.IsPretransitive G Γ.Dart ↔ MulAction.IsPretransitive L Ω := by
  have hloc_tr : ∀ v : V,
      MulAction.IsPretransitive (MulAction.stabilizer G v) (Γ.neighborSet v) ↔
        MulAction.IsPretransitive L Ω := fun v ↦ by
    rw [← MulAction.isPretransitive_inducedPermGroup_iff, ← localPermGroup_def]
    exact (h.isPermIso_localPermGroup v).isPretransitive_iff
  refine ⟨fun hdart ↦ ?_, fun hL ↦ ⟨fun d₁ d₂ ↦ ?_⟩⟩
  · obtain ⟨v₀⟩ := h.connected.nonempty
    rw [← hloc_tr v₀]
    refine ⟨fun w₁ w₂ ↦ ?_⟩
    obtain ⟨g, hg⟩ := hdart.exists_smul_eq (Γ.dartOfNeighborSet v₀ w₁) (Γ.dartOfNeighborSet v₀ w₂)
    have hgv₀ : g • v₀ = v₀ := by
      change g.val (Γ.dartOfNeighborSet v₀ w₁).fst = (Γ.dartOfNeighborSet v₀ w₂).fst
      rw [← subgroup_smul_dart_fst, hg]
    refine ⟨⟨g, hgv₀⟩, Subtype.ext ?_⟩
    change g.val (Γ.dartOfNeighborSet v₀ w₁).snd = (Γ.dartOfNeighborSet v₀ w₂).snd
    rw [← subgroup_smul_dart_snd, hg]
  · have := h.isPretransitive
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G d₁.fst d₂.fst
    let v := d₂.fst
    have hg_fst : (g • d₁).fst = v := hg
    let w₁ : Γ.neighborSet v := ⟨(g • d₁).snd, (Γ.mem_neighborSet v _).mpr (hg_fst ▸ (g • d₁).adj)⟩
    let w₂ : Γ.neighborSet v := ⟨d₂.snd, (Γ.mem_neighborSet v _).mpr d₂.adj⟩
    obtain ⟨s, hs⟩ := ((hloc_tr v).mpr hL).exists_smul_eq w₁ w₂
    refine ⟨s.val * g, Dart.ext _ _ (Prod.ext ?_ ?_)⟩
    · change s.val.val (g • d₁).fst = v
      rw [hg_fst]
      exact s.property
    · change ((s • w₁ : Γ.neighborSet v) : V) = w₂.val
      rw [hs]

/-- On a nonempty permutation domain $\Omega$, a locally-$L$ pair $(\Gamma, G)$ is
$(G, 1)$-arc-transitive (`SimpleGraph.IsGroupSArcTransitive Γ G 1`) if and only if $L$ acts
pretransitively on $\Omega$. -/
theorem IsLocallyPerm.isGroupSArcTransitive_one_iff [Nonempty Ω] {G : Subgroup (Γ ≃g Γ)}
    {L : Subgroup (Equiv.Perm Ω)} (h : Γ.IsLocallyPerm G L) :
    Γ.IsGroupSArcTransitive G 1 ↔ MulAction.IsPretransitive L Ω := by
  rw [← h.isPretransitive_dart_iff, isGroupSArcTransitive_iff]
  refine ⟨fun ⟨_, _, _, hsarc⟩ ↦ ⟨fun d₁ d₂ ↦ ?_⟩, fun hdart ↦ ⟨le_rfl, ?_, h.isPretransitive, ?_⟩⟩
  · let γ₁ : Γ.SArc 1 := SArc.mk (fun i ↦ if (i : ℕ) = 0 then d₁.fst else d₁.snd)
      ⟨fun i ↦ match i with | ⟨0, _⟩ => d₁.adj, fun _ _ hij ↦ by omega⟩
    let γ₂ : Γ.SArc 1 := SArc.mk (fun i ↦ if (i : ℕ) = 0 then d₂.fst else d₂.snd)
      ⟨fun i ↦ match i with | ⟨0, _⟩ => d₂.adj, fun _ _ hij ↦ by omega⟩
    obtain ⟨g, hg⟩ := hsarc.exists_smul_eq γ₁ γ₂
    exact ⟨g, Dart.ext _ _ (Prod.ext (DFunLike.congr_fun hg 0) (DFunLike.congr_fun hg 1))⟩
  · obtain ⟨v₀⟩ := h.connected.nonempty
    obtain ⟨e⟩ := h.isPermIso_localPermGroup v₀
    let w₀ : Γ.neighborSet v₀ := e.equiv.symm (Classical.arbitrary Ω)
    exact ⟨SArc.mk (fun i ↦ if (i : ℕ) = 0 then v₀ else w₀.val)
      ⟨fun i ↦ match i with | ⟨0, _⟩ => w₀.property, fun _ _ hij ↦ by omega⟩⟩
  · refine ⟨fun γ₁ γ₂ ↦ ?_⟩
    let d₁ : Γ.Dart := ⟨(γ₁ 0, γ₁ 1), γ₁.adj_castSucc_succ 0⟩
    let d₂ : Γ.Dart := ⟨(γ₂ 0, γ₂ 1), γ₂.adj_castSucc_succ 0⟩
    obtain ⟨g, hg⟩ := hdart.exists_smul_eq d₁ d₂
    refine ⟨g, SArc.ext fun i ↦ match i with
      | 0 => congrArg (fun d : Γ.Dart ↦ d.fst) hg
      | 1 => congrArg (fun d : Γ.Dart ↦ d.snd) hg⟩

end LocalAction

end SimpleGraph
