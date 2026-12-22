module

public import PaperLib.LinearAlgebra.GeneralLinearGroup.ScalarCenter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RepresentationTheory.Pseudoreflection

/-!
# Linear Reflections, Unitary Root Reflections, and Maximal Reflection Overgroups

Coordinate-free and coordinate-realized foundations for linear reflections, definite Hermitian
inner product spaces, unitary root reflections, central scalar homotheties, collineation and hidden
reflections, maximal reflection overgroups, and rank-$2$ dihedral $G(2, 1, 2)$ witnesses.

## Main declarations

- `LinearEquiv.IsReflection`, `LinearEquiv.quotFixedSubmoduleEquivRange`, `Subgroup.reflections`,
  `Subgroup.reflectionSubgroup`, `Subgroup.IsReflectionGroup`, `Subgroup.IsReflectionGeneratingSet`,
  `Subgroup.fixedSubmodule`, `Subgroup.reflectionRank`, `Subgroup.IsNormalIn`,
  `Subgroup.linearRepresentation`, `Subgroup.map_pseudoreflectionSubgroup_linearRepresentation`.
- `ComplexReflectionGroup.IsHermitianInner`, `LinearEquiv.IsUnitary`, `LinearEquiv.unitarySubgroup`,
  `LinearEquiv.IsUnitary.toEuclideanLinearIsometryEquiv`, `ComplexReflectionGroup.rootReflection`,
  `ComplexReflectionGroup.exists_eq_rootReflection_of_isUnitary_of_isReflection`,
  `ComplexReflectionGroup.det_rootReflection`, `ComplexReflectionGroup.primRootUnits`.
- `ComplexReflectionGroup.scalarLinearEquiv`, `LinearEquiv.IsCollineationReflection`,
  `LinearEquiv.IsHiddenReflection`, `Subgroup.maximalReflections`,
  `Subgroup.maximalReflectionGroup`, `Subgroup.IsMaximalReflectionGroup`,
  `Subgroup.missingReflections`, `ComplexReflectionGroup.dihedralG212`.

## References

* Shayne Waldron, *The quaternionic systems of imprimitivity for the reflection groups of rank
  two*, arXiv:2601.17075 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearEquiv
section DivisionRing
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
/-- The fixed submodule $V^g$ equals $\ker(\mathrm{id}_V - g)$. -/
theorem fixedSubmodule_eq_ker_id_sub (g : V ≃ₗ[K] V) :
    (g : V →ₗ[K] V).fixedSubmodule = LinearMap.ker (LinearMap.id - g.toLinearMap) := by
  ext x; rw [LinearMap.mem_fixedSubmodule_iff, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero, eq_comm]

/-- The canonical $K$-linear equivalence $V / V^g \simeq_K \mathrm{im}(\mathrm{id}_V - g)$. -/
noncomputable def quotFixedSubmoduleEquivRange (g : V ≃ₗ[K] V) :
    (V ⧸ (g : V →ₗ[K] V).fixedSubmodule) ≃ₗ[K] LinearMap.range (LinearMap.id - g.toLinearMap) :=
  (Submodule.quotEquivOfEq _ _ (fixedSubmodule_eq_ker_id_sub g)).trans
    (LinearMap.id - g.toLinearMap).quotKerEquivRange

@[simp, grind =] theorem coe_quotFixedSubmoduleEquivRange_mk (g : V ≃ₗ[K] V) (x : V) :
    ((g.quotFixedSubmoduleEquivRange (Submodule.Quotient.mk x) :
        LinearMap.range (LinearMap.id - g.toLinearMap)) : V) = x - g x := rfl

@[simp, grind =] theorem quotFixedSubmoduleEquivRange_symm_apply (g : V ≃ₗ[K] V) (x : V) :
    g.quotFixedSubmoduleEquivRange.symm ⟨x - g x, x, rfl⟩ = Submodule.Quotient.mk x :=
  g.quotFixedSubmoduleEquivRange.injective (by ext; simp)

/-- $g : V \simeq_K V$ is a *linear reflection* if $\dim_K \mathrm{im}(\mathrm{id}_V - g) = 1$. -/
def IsReflection (g : V ≃ₗ[K] V) : Prop :=
  Module.finrank K (LinearMap.range (LinearMap.id - g.toLinearMap)) = 1

@[grind =] theorem isReflection_iff (g : V ≃ₗ[K] V) :
    g.IsReflection ↔ Module.finrank K (LinearMap.range (LinearMap.id - g.toLinearMap)) = 1 := by rfl

/-- $g \in \mathrm{GL}_K(V)$ is a linear reflection iff $\dim_K(V / V^g) = 1$. -/
theorem isReflection_iff_finrank_quotient_fixedSubmodule (g : V ≃ₗ[K] V) :
    g.IsReflection ↔ Module.finrank K (V ⧸ (g : V →ₗ[K] V).fixedSubmodule) = 1 := by
  rw [isReflection_iff, ← g.quotFixedSubmoduleEquivRange.finrank_eq]

/-- Every linear reflection is distinct from the identity automorphism. -/
theorem IsReflection.ne_one {g : V ≃ₗ[K] V} (hg : g.IsReflection) : g ≠ 1 := by
  rintro rfl; rw [isReflection_iff, show LinearMap.id - (1 : V ≃ₗ[K] V).toLinearMap = 0 from
    sub_self LinearMap.id, LinearMap.range_zero, finrank_bot] at hg; exact zero_ne_one hg

@[simp] theorem not_isReflection_one : ¬ (1 : V ≃ₗ[K] V).IsReflection := fun h ↦ h.ne_one rfl

@[simp] theorem isReflection_inv_iff (g : V ≃ₗ[K] V) : g⁻¹.IsReflection ↔ g.IsReflection := by
  rw [isReflection_iff_finrank_quotient_fixedSubmodule,
    isReflection_iff_finrank_quotient_fixedSubmodule,
    show (g⁻¹ : V ≃ₗ[K] V) = g.symm from rfl, g.fixedSubmodule_symm_eq]

@[simp] theorem isReflection_conj_iff (h g : V ≃ₗ[K] V) :
    (h * g * h⁻¹).IsReflection ↔ g.IsReflection := by
  have hmap : (g : V →ₗ[K] V).fixedSubmodule.map h.toLinearMap =
      ((h * g * h⁻¹ : V ≃ₗ[K] V) : V →ₗ[K] V).fixedSubmodule := h.map_fixedSubmodule (by ext; simp)
  rw [isReflection_iff_finrank_quotient_fixedSubmodule,
    isReflection_iff_finrank_quotient_fixedSubmodule,
    ← (Submodule.Quotient.equiv _ _ h hmap).finrank_eq]

/-- On finite-dimensional $V$, $g$ is a reflection iff $g \neq 1$ and $\dim V^g + 1 = \dim V$. -/
theorem isReflection_iff_finrank_fixedSubmodule_add_one [FiniteDimensional K V] (g : V ≃ₗ[K] V) :
    g.IsReflection ↔
      g ≠ 1 ∧ Module.finrank K (g : V →ₗ[K] V).fixedSubmodule + 1 = Module.finrank K V := by
  have hsum := fixedSubmodule_eq_ker_id_sub g ▸
    LinearMap.finrank_range_add_finrank_ker (LinearMap.id - g.toLinearMap)
  exact ⟨fun h ↦ ⟨h.ne_one, by rw [(isReflection_iff g).mp h] at hsum; omega⟩,
    fun ⟨_, h⟩ ↦ by rw [isReflection_iff]; omega⟩

/-- Every linear reflection in dimension $d > 1$ has a nontrivial fixed submodule. -/
theorem fixedSubmodule_ne_bot_of_isReflection [FiniteDimensional K V] (hd : 1 < Module.finrank K V)
    {r : V ≃ₗ[K] V} (hr : r.IsReflection) : (r : V →ₗ[K] V).fixedSubmodule ≠ ⊥ := by
  have hfin := ((isReflection_iff_finrank_fixedSubmodule_add_one r).mp hr).2
  intro hbot; rw [hbot, finrank_bot] at hfin; omega
end DivisionRing
section Unitary
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [Inner K V]
/-- $g : V \simeq_K V$ is *unitary* if $\langle g(x), g(y) \rangle = \langle x, y \rangle$. -/
def IsUnitary (g : V ≃ₗ[K] V) : Prop := ∀ x y : V, inner K (g x) (g y) = inner K x y

@[grind =] theorem isUnitary_iff {g : V ≃ₗ[K] V} :
    g.IsUnitary ↔ ∀ x y : V, inner K (g x) (g y) = inner K x y := Iff.rfl

@[simp] theorem isUnitary_one : (1 : V ≃ₗ[K] V).IsUnitary := fun _ _ ↦ rfl

/-- The product of two unitary linear automorphisms is unitary. -/
theorem IsUnitary.mul {g h : V ≃ₗ[K] V} (hg : g.IsUnitary) (hh : h.IsUnitary) :
    (g * h).IsUnitary := fun x y ↦ (hg (h x) (h y)).trans (hh x y)

/-- The inverse of a unitary linear automorphism is unitary. -/
theorem IsUnitary.inv {g : V ≃ₗ[K] V} (hg : g.IsUnitary) : g⁻¹.IsUnitary :=
  fun x y ↦ by simpa using (hg (g⁻¹ x) (g⁻¹ y)).symm

variable (K V) in
/-- The subgroup $\mathrm{U}(V) \le \mathrm{GL}_K(V)$ of unitary linear automorphisms of $V$. -/
def unitarySubgroup : Subgroup (V ≃ₗ[K] V) :=
  { carrier := {g | g.IsUnitary}, mul_mem' := IsUnitary.mul, one_mem' := isUnitary_one,
    inv_mem' := IsUnitary.inv }

@[simp, grind =] theorem mem_unitarySubgroup_iff {g : V ≃ₗ[K] V} :
    g ∈ unitarySubgroup K V ↔ g.IsUnitary := Iff.rfl
end Unitary
end LinearEquiv

namespace Subgroup
section IsNormalIn
variable {Γ : Type*} [Group Γ]
/-- Relative normality of subgroups $N, G \le \Gamma$: $N \le G$ and $G$ normalizes $N$. -/
def IsNormalIn (N G : Subgroup Γ) : Prop := N ≤ G ∧ ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N

@[grind =] theorem isNormalIn_iff {N G : Subgroup Γ} :
    N.IsNormalIn G ↔ N ≤ G ∧ ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N := Iff.rfl

@[simp] theorem bot_isNormalIn (G : Subgroup Γ) : (⊥ : Subgroup Γ).IsNormalIn G :=
  ⟨bot_le, fun _ _ _ hn ↦ by rw [mem_bot] at hn ⊢; simp [hn]⟩
end IsNormalIn
section ReflectionSubgroup
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
/-- The set $\mathcal{R}(G) = \{g \in G \mid g\text{ is a reflection}\}$ of reflections in $G$. -/
def reflections (G : Subgroup (V ≃ₗ[K] V)) : Set (V ≃ₗ[K] V) := {g ∈ G | g.IsReflection}

@[simp, grind =] theorem mem_reflections_iff {G : Subgroup (V ≃ₗ[K] V)} {g : V ≃ₗ[K] V} :
    g ∈ G.reflections ↔ g ∈ G ∧ g.IsReflection := Iff.rfl

/-- The reflections in $G$ form a subset of the carrier of $G$. -/
theorem reflections_subset (G : Subgroup (V ≃ₗ[K] V)) : G.reflections ⊆ G := fun _ hg ↦ hg.1

/-- Monotonicity of `Subgroup.reflections` with respect to subgroup inclusion. -/
theorem reflections_mono {H G : Subgroup (V ≃ₗ[K] V)} (h : H ≤ G) : H.reflections ⊆ G.reflections :=
  fun _ ⟨hgH, hr⟩ ↦ ⟨h hgH, hr⟩

@[simp] theorem reflections_bot : (⊥ : Subgroup (V ≃ₗ[K] V)).reflections = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, hr⟩ ↦
    LinearEquiv.not_isReflection_one (mem_bot.mp h1 ▸ hr)

/-- The reflection subgroup $G_{\mathrm{refl}} = \langle \mathcal{R}(G) \rangle$. -/
def reflectionSubgroup (G : Subgroup (V ≃ₗ[K] V)) : Subgroup (V ≃ₗ[K] V) := closure G.reflections

theorem reflectionSubgroup_def (G : Subgroup (V ≃ₗ[K] V)) :
    G.reflectionSubgroup = closure G.reflections := rfl

/-- The reflection subgroup $G_{\mathrm{refl}}$ is contained in $G$. -/
theorem reflectionSubgroup_le (G : Subgroup (V ≃ₗ[K] V)) : G.reflectionSubgroup ≤ G :=
  (closure_le G).mpr G.reflections_subset

@[simp] theorem reflections_reflectionSubgroup (G : Subgroup (V ≃ₗ[K] V)) :
    G.reflectionSubgroup.reflections = G.reflections :=
  Set.Subset.antisymm (reflections_mono G.reflectionSubgroup_le) fun _ hr ↦
    ⟨subset_closure hr, hr.2⟩

@[simp] theorem reflectionSubgroup_idem (G : Subgroup (V ≃ₗ[K] V)) :
    G.reflectionSubgroup.reflectionSubgroup = G.reflectionSubgroup := by
  rw [reflectionSubgroup_def, reflections_reflectionSubgroup, ← reflectionSubgroup_def]

/-- Conjugation by $g \in \mathrm{GL}_K(V)$ commutes with taking `reflectionSubgroup`. -/
theorem map_conj_reflectionSubgroup (g : V ≃ₗ[K] V) (G : Subgroup (V ≃ₗ[K] V)) :
    G.reflectionSubgroup.map (MulAut.conj g).toMonoidHom =
      (G.map (MulAut.conj g).toMonoidHom).reflectionSubgroup := by
  rw [reflectionSubgroup_def, reflectionSubgroup_def,
    MonoidHom.map_closure (MulAut.conj g).toMonoidHom G.reflections]
  congr 1; ext x; simp only [Set.mem_image, mem_reflections_iff, mem_map,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
  exact ⟨fun ⟨r, ⟨hrG, hr⟩, hx⟩ ↦ ⟨⟨r, hrG, hx⟩, hx ▸ (LinearEquiv.isReflection_conj_iff g r).2 hr⟩,
    fun ⟨⟨r, hrG, hx⟩, hrx⟩ ↦ ⟨r, ⟨hrG, (LinearEquiv.isReflection_conj_iff g r).1 (hx ▸ hrx)⟩, hx⟩⟩

/-- If $N$ is normal in $G$, then $N_{\mathrm{refl}}$ is also normal in $G$. -/
theorem IsNormalIn.reflectionSubgroup {N G : Subgroup (V ≃ₗ[K] V)} (h : N.IsNormalIn G) :
    N.reflectionSubgroup.IsNormalIn G := by
  refine ⟨N.reflectionSubgroup_le.trans h.1, fun g hgG x hx ↦ ?_⟩
  have hmap : N.reflectionSubgroup.map (MulAut.conj g).toMonoidHom ≤ N.reflectionSubgroup := by
    rw [map_conj_reflectionSubgroup]
    exact closure_mono fun _ ⟨⟨n, hnN, hy⟩, hr⟩ ↦ ⟨hy ▸ h.2 g hgG n hnN, hr⟩
  exact hmap ⟨x, hx, rfl⟩

/-- A subgroup $G \le \mathrm{GL}_K(V)$ is a *reflection group* if $G_{\mathrm{refl}} = G$. -/
def IsReflectionGroup (G : Subgroup (V ≃ₗ[K] V)) : Prop := G.reflectionSubgroup = G

@[grind =] theorem isReflectionGroup_iff {G : Subgroup (V ≃ₗ[K] V)} :
    G.IsReflectionGroup ↔ G.reflectionSubgroup = G := Iff.rfl

@[simp] theorem isReflectionGroup_bot : (⊥ : Subgroup (V ≃ₗ[K] V)).IsReflectionGroup := by
  rw [isReflectionGroup_iff, reflectionSubgroup_def, reflections_bot, closure_empty]

/-- For every subgroup $G \le \mathrm{GL}_K(V)$, $G_{\mathrm{refl}}$ is a reflection group. -/
theorem isReflectionGroup_reflectionSubgroup (G : Subgroup (V ≃ₗ[K] V)) :
    G.reflectionSubgroup.IsReflectionGroup := G.reflectionSubgroup_idem

/-- Any subgroup generated by a set of linear reflections is a reflection group. -/
theorem isReflectionGroup_closure_of_forall_isReflection {S : Set (V ≃ₗ[K] V)}
    (hS : ∀ s ∈ S, s.IsReflection) : (closure S).IsReflectionGroup :=
  le_antisymm (reflectionSubgroup_le _) (closure_mono fun s hs ↦ ⟨subset_closure hs, hS s hs⟩)

/-- The join $H_1 \sqcup H_2$ of two reflection groups is a reflection group. -/
theorem IsReflectionGroup.sup {H₁ H₂ : Subgroup (V ≃ₗ[K] V)}
    (h₁ : H₁.IsReflectionGroup) (h₂ : H₂.IsReflectionGroup) : (H₁ ⊔ H₂).IsReflectionGroup :=
  le_antisymm (reflectionSubgroup_le _)
    (sup_le (h₁.symm.trans_le (closure_mono (reflections_mono le_sup_left)))
      (h₂.symm.trans_le (closure_mono (reflections_mono le_sup_right))))

/-- $S$ is a *reflection generating set* for $G$ if all $s \in S$ are reflections generating $G$. -/
def IsReflectionGeneratingSet (G : Subgroup (V ≃ₗ[K] V)) (S : Set (V ≃ₗ[K] V)) : Prop :=
  (∀ s ∈ S, s.IsReflection) ∧ closure S = G

@[simp, grind =] theorem isReflectionGeneratingSet_iff {G : Subgroup (V ≃ₗ[K] V)}
    {S : Set (V ≃ₗ[K] V)} :
    G.IsReflectionGeneratingSet S ↔ (∀ s ∈ S, s.IsReflection) ∧ closure S = G := Iff.rfl

/-- Every reflection generating set of $G$ is contained in $\mathcal{R}(G)$. -/
theorem IsReflectionGeneratingSet.subset_reflections {G : Subgroup (V ≃ₗ[K] V)}
    {S : Set (V ≃ₗ[K] V)} (hS : G.IsReflectionGeneratingSet S) : S ⊆ G.reflections :=
  fun s hs ↦ ⟨hS.2 ▸ subset_closure hs, hS.1 s hs⟩

/-- A subgroup admitting a reflection generating set is a reflection group. -/
theorem IsReflectionGeneratingSet.isReflectionGroup {G : Subgroup (V ≃ₗ[K] V)}
    {S : Set (V ≃ₗ[K] V)} (hS : G.IsReflectionGeneratingSet S) : G.IsReflectionGroup :=
  hS.2 ▸ isReflectionGroup_closure_of_forall_isReflection hS.1

/-- The pointwise fixed submodule $V^G = \bigcap_{g \in G} V^g$ of $G \le \mathrm{GL}_K(V)$. -/
def fixedSubmodule (G : Subgroup (V ≃ₗ[K] V)) : Submodule K V :=
  ⨅ g ∈ G, (g : V →ₗ[K] V).fixedSubmodule

@[simp, grind =] theorem mem_fixedSubmodule_iff {G : Subgroup (V ≃ₗ[K] V)} {x : V} :
    x ∈ G.fixedSubmodule ↔ ∀ g ∈ G, g x = x := by simp [fixedSubmodule]

@[simp] theorem fixedSubmodule_bot : (⊥ : Subgroup (V ≃ₗ[K] V)).fixedSubmodule = ⊤ := by ext; simp

/-- Antitonicity of `Subgroup.fixedSubmodule` with respect to subgroup inclusion. -/
theorem fixedSubmodule_anti {H G : Subgroup (V ≃ₗ[K] V)} (h : H ≤ G) :
    G.fixedSubmodule ≤ H.fixedSubmodule := biInf_mono h

@[simp] theorem fixedSubmodule_sup (H₁ H₂ : Subgroup (V ≃ₗ[K] V)) :
    (H₁ ⊔ H₂).fixedSubmodule = H₁.fixedSubmodule ⊓ H₂.fixedSubmodule := by
  refine le_antisymm (le_inf (fixedSubmodule_anti le_sup_left) (fixedSubmodule_anti le_sup_right))
    fun x hx ↦ mem_fixedSubmodule_iff.mpr fun g hg ↦ ?_
  rw [sup_eq_closure] at hg; induction hg using closure_induction with
  | mem g hg => exact hg.elim (mem_fixedSubmodule_iff.mp hx.1 g) (mem_fixedSubmodule_iff.mp hx.2 g)
  | one => rfl | mul _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | inv g _ ih => simpa using congr_arg (fun v : V ↦ g⁻¹ v) ih.symm

/-- The reflection rank $\dim_K(V / V^G)$ of $G \le \mathrm{GL}_K(V)$. -/
noncomputable def reflectionRank (G : Subgroup (V ≃ₗ[K] V)) : ℕ :=
  Module.finrank K (V ⧸ G.fixedSubmodule)

/-- On finite-dimensional $V$, $\mathrm{rank}_{\mathrm{refl}}(G) = \dim_K V - \dim_K V^G$. -/
theorem reflectionRank_eq_sub [FiniteDimensional K V] (G : Subgroup (V ≃ₗ[K] V)) :
    G.reflectionRank = Module.finrank K V - Module.finrank K G.fixedSubmodule := by
  have h := Submodule.finrank_quotient_add_finrank G.fixedSubmodule; rw [reflectionRank]; omega

/-- On finite-dimensional $V$, `Subgroup.reflectionRank` is monotone in the subgroup. -/
theorem reflectionRank_mono [FiniteDimensional K V] {H G : Subgroup (V ≃ₗ[K] V)} (h : H ≤ G) :
    H.reflectionRank ≤ G.reflectionRank := by
  have hle := Submodule.finrank_mono (fixedSubmodule_anti h)
  rw [reflectionRank_eq_sub, reflectionRank_eq_sub]; omega
end ReflectionSubgroup
section LinearRepresentation
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- The tautological $K$-linear representation of $G \le \mathrm{GL}_K(V)$ on $V$. -/
def linearRepresentation (G : Subgroup (V ≃ₗ[K] V)) : Representation K G V :=
  { toFun := fun g ↦ (g.val : V →ₗ[K] V), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem linearRepresentation_apply (G : Subgroup (V ≃ₗ[K] V)) (g : G) (v : V) :
    G.linearRepresentation g v = g.val v := rfl

/-- **TauCeti Bridge**: `pseudoreflectionSubgroup` of `G.linearRepresentation` maps to `G_refl`. -/
theorem map_pseudoreflectionSubgroup_linearRepresentation (G : Subgroup (V ≃ₗ[K] V)) :
    (G.linearRepresentation.pseudoreflectionSubgroup).map G.subtype = G.reflectionSubgroup := by
  rw [Representation.pseudoreflectionSubgroup_def, MonoidHom.map_closure, reflectionSubgroup_def]
  congr 1; ext x; exact ⟨fun ⟨⟨g, hg⟩, hr, hgx⟩ ↦ hgx ▸
    ⟨hg, (LinearEquiv.isReflection_iff_finrank_quotient_fixedSubmodule g).mpr hr⟩, fun ⟨hx, hr⟩ ↦
    ⟨⟨x, hx⟩, (LinearEquiv.isReflection_iff_finrank_quotient_fixedSubmodule x).mp hr, rfl⟩⟩
end LinearRepresentation
end Subgroup

namespace ComplexReflectionGroup
/-- Mixin class asserting that `Inner K V` is a definite Hermitian sesquilinear inner product. -/
class IsHermitianInner (K V : Type*) [DivisionRing K] [StarRing K] [AddCommGroup V] [Module K V]
    [Inner K V] : Prop where
  /-- Additivity in the second argument. -/
  inner_add_right : ∀ a x y : V, inner K a (x + y) = inner K a x + inner K a y
  /-- $K$-linearity in the second argument. -/
  inner_smul_right : ∀ a x : V, ∀ c : K, inner K a (c • x) = c * inner K a x
  /-- Hermitian symmetry under `star`. -/
  inner_symm : ∀ x y : V, star (inner K y x) = inner K x y
  /-- Anisotropy (definiteness): $\langle a, a \rangle = 0 \iff a = 0$. -/
  inner_self_eq_zero : ∀ {a : V}, inner K a a = 0 ↔ a = 0

/-- Every `InnerProductSpace` over an `RCLike` scalar field satisfies `IsHermitianInner`. -/
instance instIsHermitianInnerOfInnerProductSpace {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] : IsHermitianInner 𝕜 V :=
  ⟨inner_add_right, fun a x c ↦ inner_smul_right a x c,
    fun x y ↦ InnerProductSpace.conj_inner_symm x y, inner_self_eq_zero⟩

/-- Negative witness: on any nontrivial module $V$, the zero pairing fails `IsHermitianInner`. -/
theorem not_isHermitianInner_zero (K V : Type*) [DivisionRing K] [StarRing K]
    [AddCommGroup V] [Module K V] [Nontrivial V] :
    ¬ @IsHermitianInner K V _ _ _ _ ⟨fun _ _ ↦ 0⟩ := fun h ↦
  let inst : Inner K V := ⟨fun _ _ ↦ 0⟩
  let ⟨a, ha⟩ := exists_ne (0 : V)
  ha ((@IsHermitianInner.inner_self_eq_zero K V _ _ _ _ inst h a).mp rfl)

/-- Every element in the subgroup generated by a set of unitary automorphisms is unitary. -/
theorem isUnitary_of_mem_closure {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [Inner K V] {S : Set (V ≃ₗ[K] V)} (hS : ∀ s ∈ S, s.IsUnitary) {g : V ≃ₗ[K] V}
    (hg : g ∈ Subgroup.closure S) : g.IsUnitary := by
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact hS s hs | one => exact LinearEquiv.isUnitary_one
  | mul _ _ _ _ ih₁ ih₂ => exact ih₁.mul ih₂ | inv _ _ ih => exact ih.inv
section Sesquilinear
variable {K V : Type*} [DivisionRing K] [StarRing K] [AddCommGroup V] [Module K V]
  [Inner K V] [IsHermitianInner K V]
@[simp] theorem hermitianInner_zero_right (a : V) : inner K a 0 = 0 := by
  simpa using (IsHermitianInner.inner_add_right (K := K) a 0 0).symm

/-- Conjugate-linearity of a Hermitian inner product in the first argument. -/
theorem hermitianInner_smul_left (a x : V) (c : K) : inner K (c • a) x = inner K a x * star c := by
  rw [← IsHermitianInner.inner_symm, IsHermitianInner.inner_smul_right, star_mul,
    IsHermitianInner.inner_symm]

/-- Additivity of a Hermitian inner product in the first argument. -/
theorem hermitianInner_add_left (a b x : V) : inner K (a + b) x = inner K a x + inner K b x := by
  rw [← IsHermitianInner.inner_symm, IsHermitianInner.inner_add_right, star_add,
    IsHermitianInner.inner_symm, IsHermitianInner.inner_symm]

/-- Subtraction law for a Hermitian inner product in the second argument. -/
theorem hermitianInner_sub_right (a x y : V) : inner K a (x - y) = inner K a x - inner K a y := by
  rw [sub_eq_add_neg, IsHermitianInner.inner_add_right, ← neg_one_smul K y,
    IsHermitianInner.inner_smul_right, neg_one_mul, sub_eq_add_neg]

/-- Subtraction law for a Hermitian inner product in the first argument. -/
theorem hermitianInner_sub_left (a b x : V) : inner K (a - b) x = inner K a x - inner K b x := by
  rw [← IsHermitianInner.inner_symm, hermitianInner_sub_right, star_sub,
    IsHermitianInner.inner_symm, IsHermitianInner.inner_symm]

@[simp] theorem hermitianInner_zero_left (x : V) : inner K 0 x = 0 := by
  rw [← IsHermitianInner.inner_symm, hermitianInner_zero_right, star_zero]

/-- Every nonzero vector $a$ satisfies $\langle a, a \rangle \neq 0$. -/
theorem hermitianInner_self_ne_zero {a : V} (ha : a ≠ 0) : inner K a a ≠ 0 :=
  mt IsHermitianInner.inner_self_eq_zero.mp ha
end Sesquilinear
/-- Scoped standard Hermitian inner product $\langle u, v \rangle = \sum_i u_i^* v_i$ on $K^d$. -/
scoped instance instInnerFin {K : Type*} [Ring K] [StarRing K] {d : ℕ} :
    Inner K (Fin d → K) := ⟨fun u v ↦ ∑ i, star (u i) * v i⟩

/-- Coordinate formula for `instInnerFin`. -/
theorem inner_fin_apply {K : Type*} [Ring K] [StarRing K] {d : ℕ} (u v : Fin d → K) :
    inner K u v = ∑ i : Fin d, star (u i) * v i := rfl

/-- `instInnerFin` on `Fin d → 𝕜` agrees with the `EuclideanSpace 𝕜 (Fin d)` inner product. -/
theorem inner_fin_eq_euclideanSpace_inner {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (u v : Fin d → 𝕜) :
    inner 𝕜 u v = inner 𝕜 ((EuclideanSpace.equiv (Fin d) 𝕜).symm u)
      ((EuclideanSpace.equiv (Fin d) 𝕜).symm v) := by
  rw [inner_fin_apply, EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

/-- Scoped `IsHermitianInner` instance for the standard Hermitian inner product on `Fin d → ℂ`. -/
scoped instance instIsHermitianInnerFinComplex {d : ℕ} : IsHermitianInner ℂ (Fin d → ℂ) :=
  ⟨fun _ _ _ ↦ by simp [inner_fin_eq_euclideanSpace_inner, inner_add_right],
    fun _ _ _ ↦ by simp [inner_fin_eq_euclideanSpace_inner, inner_smul_right],
    fun _ _ ↦ by simp [inner_fin_eq_euclideanSpace_inner],
    by simp [inner_fin_eq_euclideanSpace_inner]⟩

/-- Isometric transport of a unitary automorphism of `Fin d → 𝕜` to `EuclideanSpace 𝕜 (Fin d)`. -/
noncomputable def _root_.LinearEquiv.IsUnitary.toEuclideanLinearIsometryEquiv {𝕜 : Type*}
    [RCLike 𝕜] {d : ℕ} {g : (Fin d → 𝕜) ≃ₗ[𝕜] (Fin d → 𝕜)} (hg : g.IsUnitary) :
    EuclideanSpace 𝕜 (Fin d) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  LinearEquiv.isometryOfInner (((EuclideanSpace.equiv (Fin d) 𝕜).toLinearEquiv.trans g).trans
    (EuclideanSpace.equiv (Fin d) 𝕜).symm.toLinearEquiv) fun x y ↦ by
      simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
      rw [← inner_fin_eq_euclideanSpace_inner, hg, inner_fin_eq_euclideanSpace_inner]; simp

@[simp, grind =] theorem _root_.LinearEquiv.IsUnitary.coe_toEuclideanLinearIsometryEquiv_apply
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {g : (Fin d → 𝕜) ≃ₗ[𝕜] (Fin d → 𝕜)} (hg : g.IsUnitary)
    (x : EuclideanSpace 𝕜 (Fin d)) :
    EuclideanSpace.equiv (Fin d) 𝕜 (hg.toEuclideanLinearIsometryEquiv x) =
      g (EuclideanSpace.equiv (Fin d) 𝕜 x) := rfl

@[simp, grind =] theorem _root_.LinearEquiv.IsUnitary.coe_toEuclideanLinearIsometryEquiv_symm_apply
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {g : (Fin d → 𝕜) ≃ₗ[𝕜] (Fin d → 𝕜)} (hg : g.IsUnitary)
    (x : EuclideanSpace 𝕜 (Fin d)) :
    EuclideanSpace.equiv (Fin d) 𝕜 (hg.toEuclideanLinearIsometryEquiv.symm x) =
      g.symm (EuclideanSpace.equiv (Fin d) 𝕜 x) := rfl

/-- Every unitary subgroup on a nontrivial `RCLike` Hermitian space is proper ($G \neq \top$). -/
theorem ne_top_of_forall_isUnitary {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [Inner 𝕜 V] [IsHermitianInner 𝕜 V] [Nontrivial V]
    {G : Subgroup (V ≃ₗ[𝕜] V)} (hU : ∀ g ∈ G, g.IsUnitary) : G ≠ ⊤ := fun htop ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let dil : V ≃ₗ[𝕜] V := Units.mk0 (2 : 𝕜) two_ne_zero • LinearEquiv.refl 𝕜 V
  have hu := hU dil (htop ▸ Subgroup.mem_top _) v v
  rw [show dil v = (2 : 𝕜) • v from rfl, hermitianInner_smul_left,
    IsHermitianInner.inner_smul_right, star_ofNat] at hu
  exact (mul_ne_zero three_ne_zero (hermitianInner_self_ne_zero hv))
    (by linear_combination hu : (3 : 𝕜) * inner 𝕜 v v = 0)
section RootReflections
variable {K V : Type*} [DivisionRing K] [StarRing K] [AddCommGroup V] [Module K V]
  [Inner K V] [IsHermitianInner K V]
variable (K) in
/-- The orthogonal complement hyperplane $a^\perp = \{x \in V \mid \langle a, x \rangle = 0\}$. -/
def orthogonalHyperplane (a : V) : Submodule K V :=
  { carrier := {x | inner K a x = 0}, zero_mem' := hermitianInner_zero_right a,
    add_mem' := fun hx hy ↦ by
      rw [Set.mem_ofPred_eq, IsHermitianInner.inner_add_right, hx, hy, add_zero],
    smul_mem' := fun _ _ hx ↦ by
      rw [Set.mem_ofPred_eq, IsHermitianInner.inner_smul_right, hx, mul_zero] }

@[simp, grind =] theorem mem_orthogonalHyperplane_iff {a x : V} :
    x ∈ orthogonalHyperplane K a ↔ inner K a x = 0 := Iff.rfl

@[simp] theorem orthogonalHyperplane_zero : orthogonalHyperplane K (0 : V) = ⊤ := by ext; simp

private lemma sub_smul_mem_orthogonalHyperplane {a : V} (ha : a ≠ 0) (x : V) :
    x - (inner K a x * (inner K a a)⁻¹) • a ∈ orthogonalHyperplane K a := by
  rw [mem_orthogonalHyperplane_iff, hermitianInner_sub_right, IsHermitianInner.inner_smul_right,
    mul_assoc, inv_mul_cancel₀ (hermitianInner_self_ne_zero ha), mul_one, sub_self]

/-- For $a \neq 0$, the root line $K \cdot a$ and $a^\perp$ are complementary submodules of $V$. -/
theorem isCompl_span_orthogonalHyperplane {a : V} (ha : a ≠ 0) :
    IsCompl (K ∙ a) (orthogonalHyperplane K a) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hspan hx ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rcases Submodule.mem_span_singleton.mp hspan with ⟨c, rfl⟩
    rw [mem_orthogonalHyperplane_iff, IsHermitianInner.inner_smul_right] at hx
    exact (mul_eq_zero.mp hx).elim (fun h ↦ by simp [h])
      fun haa ↦ absurd haa (hermitianInner_self_ne_zero ha)
  · intro x _; simpa [add_sub_cancel] using Submodule.add_mem_sup
      (Submodule.smul_mem (K ∙ a) (inner K a x * (inner K a a)⁻¹)
        (Submodule.mem_span_singleton_self a)) (sub_smul_mem_orthogonalHyperplane (K := K) ha x)

/-- Pre-root reflection endomorphism along $a \in V$ with scalar $\xi \in K$. -/
noncomputable def preRootReflection (a : V) (ξ : K) : V →ₗ[K] V :=
  { toFun := fun x ↦ x - (inner K a x * (inner K a a)⁻¹ * (1 - ξ)) • a,
    map_add' := fun _ _ ↦ by
      simp only [IsHermitianInner.inner_add_right, right_distrib, add_smul]; abel,
    map_smul' := fun _ _ ↦ by
      simp only [IsHermitianInner.inner_smul_right, RingHom.id_apply, smul_sub, mul_assoc,
        mul_smul] }

@[simp, grind =] theorem preRootReflection_apply (a : V) (ξ : K) (x : V) :
    preRootReflection a ξ x = x - (inner K a x * (inner K a a)⁻¹ * (1 - ξ)) • a := rfl

private lemma preRootReflection_apply_self {a : V} (ha : a ≠ 0) (ξ : K) :
    preRootReflection a ξ a = ξ • a := by
  rw [preRootReflection_apply, mul_inv_cancel₀ (hermitianInner_self_ne_zero ha), one_mul,
    sub_smul, one_smul, sub_sub_cancel]

private lemma preRootReflection_comp (a : V) (ξ η : K) :
    (preRootReflection a ξ).comp (preRootReflection a η) = preRootReflection a (η * ξ) := by
  by_cases ha : a = 0
  · subst ha; ext; simp
  · ext x; rw [LinearMap.comp_apply, preRootReflection_apply a η x, map_sub, map_smul,
      preRootReflection_apply_self ha, preRootReflection_apply, preRootReflection_apply, smul_smul,
      sub_sub, ← add_smul, mul_assoc (inner K a x * (inner K a a)⁻¹) (1 - η) ξ,
      ← left_distrib (inner K a x * (inner K a a)⁻¹), sub_mul, one_mul, sub_add_sub_cancel]

/-- The invertible root reflection $r_{a, \xi} \in \mathrm{GL}_K(V)$ along $a \in V$. -/
noncomputable def rootReflection (a : V) (ξ : Kˣ) : V ≃ₗ[K] V :=
  LinearEquiv.ofLinearMap (preRootReflection a (ξ : K)) (preRootReflection a (↑ξ⁻¹ : K))
    (by rw [preRootReflection_comp, Units.inv_mul]; ext; simp)
    (by rw [preRootReflection_comp, Units.mul_inv]; ext; simp)

@[simp, grind =] theorem rootReflection_apply (a : V) (ξ : Kˣ) (x : V) :
    rootReflection a ξ x = x - (inner K a x * (inner K a a)⁻¹ * (1 - (ξ : K))) • a := rfl

@[simp] theorem toLinearMap_rootReflection (a : V) (ξ : Kˣ) :
    (rootReflection a ξ).toLinearMap = preRootReflection a (ξ : K) := rfl

@[simp] theorem rootReflection_one (a : V) : rootReflection a (1 : Kˣ) = 1 := by ext; simp

@[simp] theorem rootReflection_zero (ξ : Kˣ) : rootReflection (0 : V) ξ = 1 := by ext; simp

/-- Along a nonzero root $a \neq 0$, `rootReflection a ξ` scales $a$ by $\xi$. -/
theorem rootReflection_apply_self {a : V} (ha : a ≠ 0) (ξ : Kˣ) :
    rootReflection a ξ a = (ξ : K) • a := preRootReflection_apply_self ha (ξ : K)

/-- Every vector in $a^\perp$ is fixed by `rootReflection a ξ`. -/
theorem rootReflection_apply_of_mem_orthogonalHyperplane {a x : V}
    (hx : x ∈ orthogonalHyperplane K a) (ξ : Kˣ) : rootReflection a ξ x = x := by
  rw [mem_orthogonalHyperplane_iff] at hx; simp [hx]

/-- Composition of root reflections along the same root $a$: $r_{a, \xi} r_{a, \eta} =
r_{a, \eta \xi}$. -/
theorem rootReflection_mul (a : V) (ξ η : Kˣ) :
    rootReflection a ξ * rootReflection a η = rootReflection a (η * ξ) := by
  ext x; exact LinearMap.congr_fun (preRootReflection_comp a (ξ : K) (η : K)) x

@[simp] theorem rootReflection_inv (a : V) (ξ : Kˣ) :
    (rootReflection a ξ)⁻¹ = rootReflection a ξ⁻¹ := by ext; rfl

@[simp] theorem rootReflection_pow (a : V) (ξ : Kˣ) (n : ℕ) :
    (rootReflection a ξ) ^ n = rootReflection a (ξ ^ n) := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, ih, rootReflection_mul, ← pow_succ']

@[simp] theorem rootReflection_zpow (a : V) (ξ : Kˣ) (n : ℤ) :
    (rootReflection a ξ) ^ n = rootReflection a (ξ ^ n) := by
  cases n with | ofNat n => simp | negSucc n => simp

/-- For $a \neq 0$, the scalar map $\xi \mapsto r_{a, \xi}$ from $K^\times$ is injective. -/
theorem rootReflection_injective {a : V} (ha : a ≠ 0) :
    Function.Injective (rootReflection a : Kˣ → V ≃ₗ[K] V) := fun _ _ h ↦ by
  have h1 := DFunLike.congr_fun h a
  rw [rootReflection_apply_self ha, rootReflection_apply_self ha] at h1
  exact Units.ext (smul_left_injective K ha h1)

@[simp] theorem orderOf_rootReflection {a : V} (ha : a ≠ 0) (ξ : Kˣ) :
    orderOf (rootReflection a ξ) = orderOf ξ :=
  orderOf_eq_orderOf_iff.mpr fun n ↦ by
    rw [rootReflection_pow, ← rootReflection_one (K := K) a, (rootReflection_injective ha).eq_iff]

/-- When $\xi \langle a, a \rangle \xi^* = \langle a, a \rangle$, $r_{a, \xi}$ is unitary. -/
theorem isUnitary_rootReflection (a : V) (ξ : Kˣ)
    (hξ : (ξ : K) * inner K a a * star (ξ : K) = inner K a a) :
    (rootReflection a ξ).IsUnitary := by
  by_cases ha : a = 0
  · subst ha; rw [rootReflection_zero]; exact LinearEquiv.isUnitary_one
  · intro x y; set A : K := inner K a a; set α_x : K := inner K a x * A⁻¹
    set α_y : K := inner K a y * A⁻¹; have hA : A ≠ 0 := hermitianInner_self_ne_zero ha
    have hAs : star A = A := IsHermitianInner.inner_symm a a
    have hαx : A * star α_x = inner K x a := by
      rw [← hAs, ← star_mul, inv_mul_cancel_right₀ hA, IsHermitianInner.inner_symm]
    have hcy : inner K a y - (α_y * (1 - (ξ : K))) * A = α_y * ((ξ : K) * A) := by
      rw [mul_assoc α_y (1 - (ξ : K)) A, sub_mul, one_mul, mul_sub, inv_mul_cancel_right₀ hA,
        sub_sub_cancel]
    have hmid : (1 - (ξ : K)) * A + (ξ : K) * A * (1 - star (ξ : K)) = 0 := by
      rw [sub_mul, one_mul, mul_sub, mul_one, sub_add_sub_cancel, hξ, sub_self]
    calc inner K (rootReflection a ξ x) (rootReflection a ξ y)
        = inner K x y - (α_y * (1 - (ξ : K))) * inner K x a -
            (inner K a y - (α_y * (1 - (ξ : K))) * A) * star (α_x * (1 - (ξ : K))) := by
          simp only [rootReflection_apply, hermitianInner_sub_left, hermitianInner_sub_right,
            hermitianInner_smul_left, IsHermitianInner.inner_smul_right, α_x, α_y, A,
            mul_sub_left_distrib, sub_mul, mul_assoc]; abel
      _ = inner K x y - α_y * ((1 - (ξ : K)) * A + (ξ : K) * A * (1 - star (ξ : K))) * star α_x :=
          by rw [hcy, star_mul, star_sub, star_one, ← hαx]
             simp only [mul_assoc, left_distrib, right_distrib]; abel
      _ = inner K x y := by rw [hmid, mul_zero, zero_mul, sub_zero]

/-- For $\xi \in \mathrm{U}(K)$ commuting with $\langle a, a \rangle$, $r_{a, \xi}$ is unitary. -/
theorem isUnitary_rootReflection_of_commute (a : V) (ξ : unitary K)
    (hcomm : Commute (ξ.val : K) (inner K a a)) :
    (rootReflection a (Unitary.toUnits ξ)).IsUnitary :=
  isUnitary_rootReflection a _ <| by
    rw [show ((Unitary.toUnits ξ : Kˣ) : K) = ξ.val from rfl, hcomm.eq, mul_assoc,
      (Unitary.mem_iff.mp ξ.property).2, mul_one]

/-- Every involutive root reflection $r_{a, -1}$ is unitary. -/
theorem isUnitary_rootReflection_neg_one (a : V) :
    (rootReflection a (-1 : Kˣ)).IsUnitary := isUnitary_rootReflection a (-1 : Kˣ) (by simp)

/-- Conjugating $r_{a, \xi}$ by a unitary automorphism $g$ yields $r_{g(a), \xi}$. -/
theorem conj_rootReflection {g : V ≃ₗ[K] V} (hg : g.IsUnitary) (a : V) (ξ : Kˣ) :
    g * rootReflection a ξ * g⁻¹ = rootReflection (g a) ξ := by
  ext x; change g (rootReflection a ξ (g.symm x)) = rootReflection (g a) ξ x
  rw [rootReflection_apply, rootReflection_apply, map_sub, map_smul, ← hg a (g.symm x),
    g.apply_symm_apply, hg a a]

/-- For $a \neq 0$ and $\xi \neq 1$, the fixed submodule of $r_{a, \xi}$ is $a^\perp$. -/
theorem fixedSubmodule_rootReflection {a : V} (ha : a ≠ 0) {ξ : Kˣ} (hξ : ξ ≠ 1) :
    (rootReflection a ξ : V →ₗ[K] V).fixedSubmodule = orthogonalHyperplane K a := by
  have hξ' : (1 : K) - (ξ : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm fun h ↦ hξ (Units.ext h))
  ext x; rw [LinearMap.mem_fixedSubmodule_iff, mem_orthogonalHyperplane_iff,
    LinearEquiv.coe_toLinearMap,
    rootReflection_apply, sub_eq_self, smul_eq_zero, or_iff_left ha, mul_eq_zero, or_iff_left hξ',
    mul_eq_zero, or_iff_left (inv_ne_zero (hermitianInner_self_ne_zero ha))]

/-- For $a \neq 0$ and $\xi \neq 1$, $\mathrm{im}(\mathrm{id}_V - r_{a, \xi}) = K \cdot a$. -/
theorem range_one_sub_rootReflection {a : V} (ha : a ≠ 0) {ξ : Kˣ} (hξ : ξ ≠ 1) :
    LinearMap.range (LinearMap.id - (rootReflection a ξ).toLinearMap) = K ∙ a := by
  have hξ' : (1 : K) - (ξ : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm fun h ↦ hξ (Units.ext h))
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem a _).mpr ⟨((1 - (ξ : K))⁻¹) • a, ?_⟩)
  · rintro _ ⟨x, rfl⟩; rw [LinearMap.sub_apply, LinearMap.id_apply, toLinearMap_rootReflection,
      preRootReflection_apply, sub_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  · rw [LinearMap.sub_apply, LinearMap.id_apply, toLinearMap_rootReflection, map_smul,
      preRootReflection_apply_self ha, smul_smul, ← sub_smul, ← mul_one_sub,
      inv_mul_cancel₀ hξ', one_smul]

/-- `rootReflection a ξ` is a linear reflection if and only if $a \neq 0$ and $\xi \neq 1$. -/
@[grind =] theorem isReflection_rootReflection_iff (a : V) (ξ : Kˣ) :
    (rootReflection a ξ).IsReflection ↔ a ≠ 0 ∧ ξ ≠ 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hξ⟩ ↦ ?_⟩
  · rintro rfl; exact LinearEquiv.not_isReflection_one (rootReflection_zero (V := V) ξ ▸ h)
  · rintro rfl; exact LinearEquiv.not_isReflection_one (rootReflection_one (K := K) a ▸ h)
  · rw [LinearEquiv.isReflection_iff, range_one_sub_rootReflection ha hξ, finrank_span_singleton ha]

/-- In characteristic $0$, $r_{a, -1}$ is a linear reflection for every nonzero $a \neq 0$. -/
theorem isReflection_rootReflection_neg_one [CharZero K] {a : V} (ha : a ≠ 0) :
    (rootReflection a (-1 : Kˣ)).IsReflection := by
  refine (isReflection_rootReflection_iff a (-1 : Kˣ)).mpr ⟨ha, fun h ↦ two_ne_zero (α := K) ?_⟩
  have hval : (-1 : K) = 1 := congr_arg Units.val h
  rw [← one_add_one_eq_two]; nth_rw 1 [← hval]; exact neg_add_cancel 1

/-- If $r_{a, \xi} \in G$ ($a \neq 0$, $\xi \neq 1$), every vector in $V^G$ is orthogonal to $a$. -/
theorem inner_eq_zero_of_mem_fixedSubmodule_of_rootReflection_mem
    {G : Subgroup (V ≃ₗ[K] V)} {a x : V} {ξ : Kˣ}
    (ha : a ≠ 0) (hξ : ξ ≠ 1) (hr : rootReflection a ξ ∈ G) (hx : x ∈ G.fixedSubmodule) :
    inner K a x = 0 := by
  have hfix : x ∈ (rootReflection a ξ : V →ₗ[K] V).fixedSubmodule :=
    LinearMap.mem_fixedSubmodule_iff.mpr (Subgroup.mem_fixedSubmodule_iff.mp hx _ hr)
  rwa [fixedSubmodule_rootReflection ha hξ, mem_orthogonalHyperplane_iff] at hfix
end RootReflections
section RootReflectionsField
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  [Inner K V] [IsHermitianInner K V]
/-- Over a commutative star field $K$, $r_{a, \xi} r_{a, \eta} = r_{a, \xi \eta}$. -/
theorem rootReflection_mul_of_comm (a : V) (ξ η : Kˣ) :
    rootReflection a ξ * rootReflection a η = rootReflection a (ξ * η) := by
  rw [rootReflection_mul, mul_comm]

/-- Over a commutative star field $K$, $r_{a, \xi}$ is unitary for every $\xi \in \mathrm{U}(K)$. -/
theorem isUnitary_rootReflection_of_comm (a : V) (ξ : unitary K) :
    (rootReflection a (Unitary.toUnits ξ)).IsUnitary :=
  isUnitary_rootReflection_of_commute a ξ (mul_comm _ _)

/-- Group homomorphism $\xi \mapsto r_{a, \xi}$ from $K^\times$ to $\mathrm{GL}_K(V)$. -/
noncomputable def rootReflectionHom (a : V) : Kˣ →* (V ≃ₗ[K] V) :=
  { toFun := rootReflection a, map_one' := rootReflection_one a,
    map_mul' := fun ξ η ↦ (rootReflection_mul_of_comm a ξ η).symm }

@[simp, grind =] theorem rootReflectionHom_apply (a : V) (ξ : Kˣ) :
    rootReflectionHom a ξ = rootReflection a ξ := rfl

/-- **Structure Theorem**: every unitary reflection over a field equals some $r_{a, \xi}$. -/
theorem exists_eq_rootReflection_of_isUnitary_of_isReflection {r : V ≃ₗ[K] V}
    (hu : r.IsUnitary) (hr : r.IsReflection) :
    ∃ a : V, a ≠ 0 ∧ ∃ ξ : unitary K, ξ ≠ 1 ∧ r = rootReflection a (Unitary.toUnits ξ) := by
  have hr_orig : r.IsReflection := hr
  rcases finrank_eq_one_iff'.mp ((LinearEquiv.isReflection_iff r).mp hr) with ⟨⟨a, _⟩, ha_ne, hsp⟩
  have ha : a ≠ 0 := fun h ↦ ha_ne (Subtype.ext h)
  have haa : inner K a a ≠ 0 := hermitianInner_self_ne_zero ha
  have hdiff : ∀ x : V, ∃ c : K, x - r x = c • a := fun x ↦
    let ⟨c, hc⟩ := hsp ⟨x - r x, ⟨x, rfl⟩⟩; ⟨c, (congr_arg Subtype.val hc).symm⟩
  rcases hdiff a with ⟨d, hd⟩; let ξ₀ : K := 1 - d
  have hra : r a = ξ₀ • a := by rw [sub_smul, one_smul, ← hd, sub_sub_cancel]
  have hξ_norm : ξ₀ * star ξ₀ = 1 := by
    have h1 := hu a a; rw [hra, hermitianInner_smul_left, IsHermitianInner.inner_smul_right,
      mul_assoc, mul_comm (inner K a a) (star ξ₀), ← mul_assoc] at h1
    exact (mul_eq_right₀ haa).mp h1
  let ξ : unitary K := ⟨ξ₀, Unitary.mem_iff.mpr ⟨mul_comm ξ₀ (star ξ₀) ▸ hξ_norm, hξ_norm⟩⟩
  have horth : ∀ y ∈ orthogonalHyperplane K a, r y = y := fun y hy ↦ by
    rw [mem_orthogonalHyperplane_iff] at hy; rcases hdiff y with ⟨b, hb⟩
    have h2 := hu a y; rw [hra, hermitianInner_smul_left, hy] at h2
    have hry := (mul_eq_zero.mp h2).resolve_right
      (star_ne_zero.mpr (left_ne_zero_of_mul_eq_one hξ_norm))
    have h3 : inner K a (y - r y) = 0 := by rw [hermitianInner_sub_right, hy, hry, sub_zero]
    rw [hb, IsHermitianInner.inner_smul_right] at h3
    rw [(mul_eq_zero.mp h3).resolve_right haa, zero_smul, sub_eq_zero] at hb; exact hb.symm
  have hr_eq : r = rootReflection a (Unitary.toUnits ξ) := LinearEquiv.ext fun x ↦ by
    let c : K := inner K a x * (inner K a a)⁻¹
    calc r x = r ((x - c • a) + c • a) := congr_arg r (sub_add_cancel x (c • a)).symm
      _ = (x - c • a) + c • ((Unitary.toUnits ξ : K) • a) := by
        rw [map_add, map_smul, horth _ (sub_smul_mem_orthogonalHyperplane ha x), hra]; rfl
      _ = rootReflection a (Unitary.toUnits ξ) x := by
        rw [smul_smul, rootReflection_apply, mul_sub, mul_one, sub_smul]; abel
  refine ⟨a, ha, ξ, fun h1 ↦ ?_, hr_eq⟩
  rw [h1, map_one, rootReflection_one] at hr_eq
  exact LinearEquiv.not_isReflection_one (hr_eq ▸ hr_orig)

/-- On finite-dimensional Hermitian $V$ over $K$, $\det(r_{a, \xi}) = \xi$ for $a \neq 0$. -/
@[simp] theorem det_rootReflection [FiniteDimensional K V] {a : V} (ha : a ≠ 0) (ξ : Kˣ) :
    LinearEquiv.det (rootReflection a ξ) = ξ := by
  let e := Submodule.prodEquivOfIsCompl (K ∙ a) (orthogonalHyperplane K a)
    (isCompl_span_orthogonalHyperplane ha)
  have hprod : e.symm.toLinearMap ∘ₗ preRootReflection a (ξ : K) ∘ₗ e.toLinearMap =
      LinearMap.prodMap ((ξ : K) • LinearMap.id) LinearMap.id := by
    apply LinearMap.ext; rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; apply e.injective
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    simp only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      Submodule.coe_prodEquivOfIsCompl', LinearMap.prodMap_apply, LinearMap.smul_apply,
      LinearMap.id_apply, SetLike.mk_smul_mk, map_add, map_smul, preRootReflection_apply_self ha]
    rw [smul_smul, mul_comm, ← smul_smul, preRootReflection_apply,
      mem_orthogonalHyperplane_iff.mp hy, zero_mul, zero_mul, zero_smul, sub_zero]
  apply Units.ext; rw [LinearEquiv.coe_det, toLinearMap_rootReflection,
    ← LinearMap.det_conj (preRootReflection a (ξ : K)) e.symm, LinearEquiv.symm_symm, hprod,
    LinearMap.det_prodMap, LinearMap.det_id, mul_one, LinearMap.det_smul, LinearMap.det_id,
    mul_one, finrank_span_singleton ha, pow_one]

/-- Every unitary reflection on a finite-dimensional Hermitian space has $\det r \neq 1$. -/
theorem det_ne_one_of_isUnitary_of_isReflection [FiniteDimensional K V]
    {r : V ≃ₗ[K] V} (hu : r.IsUnitary) (hr : r.IsReflection) : LinearEquiv.det r ≠ 1 := by
  rcases exists_eq_rootReflection_of_isUnitary_of_isReflection hu hr with ⟨a, ha, ξ, hξ, rfl⟩
  rw [det_rootReflection ha]; exact fun h ↦ hξ (Subtype.ext (congr_arg Units.val h))

/-- Every unitary reflection satisfies `orderOf (LinearEquiv.det r) = orderOf r`. -/
theorem orderOf_det_of_isUnitary_of_isReflection [FiniteDimensional K V]
    {r : V ≃ₗ[K] V} (hu : r.IsUnitary) (hr : r.IsReflection) :
    orderOf (LinearEquiv.det r) = orderOf r := by
  rcases exists_eq_rootReflection_of_isUnitary_of_isReflection hu hr with ⟨a, ha, ξ, -, rfl⟩
  rw [det_rootReflection ha, orderOf_rootReflection ha]
end RootReflectionsField
/-- The canonical primitive $m$-th root of unity $\omega_m = e^{2\pi i / m} \in \mathbb{C}$. -/
noncomputable def primRootComplex (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

@[simp] theorem primRootComplex_ne_zero (m : ℕ) : primRootComplex m ≠ 0 := Complex.exp_ne_zero _

/-- For $m \neq 0$, `primRootComplex m` is a primitive $m$-th root of unity in $\mathbb{C}$. -/
theorem isPrimitiveRoot_primRootComplex {m : ℕ} (hm : m ≠ 0) :
    IsPrimitiveRoot (primRootComplex m) m := by
  rw [primRootComplex, IsPrimitiveRoot.iff_def]; have hm0 : (m : ℂ) ≠ 0 := mod_cast hm
  simp only [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
  refine ⟨⟨1, by field_simp; ring⟩, fun l ⟨k, hk⟩ ↦ ?_⟩
  field_simp at hk; norm_cast at hk; exact Int.natCast_dvd_natCast.mp ⟨k, hk⟩

/-- The canonical primitive $m$-th root of unity $\omega_m \in \mathbb{C}^\times$. -/
noncomputable def primRootUnits (m : ℕ) : ℂˣ :=
  Units.mk0 (primRootComplex m) (primRootComplex_ne_zero m)

@[simp, grind =] lemma val_primRootUnits (m : ℕ) : (primRootUnits m : ℂ) = primRootComplex m := rfl

/-- For $m \neq 0$, `primRootUnits m` is a primitive $m$-th root of unity in $\mathbb{C}^\times$. -/
theorem isPrimitiveRoot_primRootUnits {m : ℕ} (hm : m ≠ 0) : IsPrimitiveRoot (primRootUnits m) m :=
  IsPrimitiveRoot.coe_units_iff.mp (isPrimitiveRoot_primRootComplex hm)

/-- On any complex Hermitian space $V$, $r_{a, \omega_m}$ ($m \neq 0$) is unitary. -/
theorem isUnitary_rootReflection_primRootUnits {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Inner ℂ V] [IsHermitianInner ℂ V] (a : V) {m : ℕ} (hm : m ≠ 0) :
    (rootReflection a (primRootUnits m)).IsUnitary := by
  refine isUnitary_rootReflection a (primRootUnits m) ?_
  have hpow : (primRootUnits m : ℂ) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, (isPrimitiveRoot_primRootUnits hm).pow_eq_one, Units.val_one]
  have hnorm : ‖(primRootUnits m : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow hm
  rw [mul_right_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
    Complex.ofReal_one, one_mul]

/-- On a complex Hermitian space $V$, $r_{a, \omega_m}$ ($a \neq 0$, $2 \le m$) is a reflection. -/
theorem isReflection_rootReflection_primRootUnits {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Inner ℂ V] [IsHermitianInner ℂ V] {a : V} (ha : a ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    (rootReflection a (primRootUnits m)).IsReflection :=
  (isReflection_rootReflection_iff a (primRootUnits m)).mpr
    ⟨ha, (isPrimitiveRoot_primRootUnits (by omega)).ne_one (by omega)⟩
section ScalarLinearEquiv
/-- Scalar homothety homomorphism $K^\times \to \mathrm{GL}_K(V)$, $c \mapsto (c \cdot -)$. -/
def scalarLinearEquiv (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :
    Kˣ →* (V ≃ₗ[K] V) :=
  { toFun := DistribMulAction.toLinearEquiv K V, map_one' := by ext; simp,
    map_mul' := fun _ _ ↦ by ext; simp [smul_smul] }
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
theorem scalarLinearEquiv_def (c : Kˣ) :
    scalarLinearEquiv K V c = DistribMulAction.toLinearEquiv K V c := rfl

@[simp, grind =] theorem scalarLinearEquiv_apply (c : Kˣ) (x : V) :
    scalarLinearEquiv K V c x = (c : K) • x := rfl

@[simp, grind =] theorem scalarLinearEquiv_symm_apply (c : Kˣ) (x : V) :
    (scalarLinearEquiv K V c).symm x = ((c⁻¹ : Kˣ) : K) • x := rfl

@[simp] theorem toLinearMap_scalarLinearEquiv (c : Kˣ) :
    (scalarLinearEquiv K V c).toLinearMap = (c : K) • LinearMap.id := by ext; rfl

@[simp, grind =] theorem scalarLinearEquiv_mul_apply (c : Kˣ) (g : V ≃ₗ[K] V) (x : V) :
    (scalarLinearEquiv K V c * g) x = (c : K) • g x := rfl

/-- `(LinearMap.GeneralLinearGroup.scalar K V c).toLinearEquiv = scalarLinearEquiv K V c`. -/
@[simp] theorem toLinearEquiv_generalLinearGroup_scalar (c : Kˣ) :
    (LinearMap.GeneralLinearGroup.scalar K V c).toLinearEquiv = scalarLinearEquiv K V c := by
  rw [LinearMap.GeneralLinearGroup.toLinearEquiv_scalar]; ext; rfl

/-- Every scalar homothety `scalarLinearEquiv K V c` commutes with all $g \in \mathrm{GL}_K(V)$. -/
theorem commute_scalarLinearEquiv (c : Kˣ) (g : V ≃ₗ[K] V) :
    Commute (scalarLinearEquiv K V c) g := by ext; simp
end ScalarLinearEquiv
section ScalarLinearEquivField
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- On a nontrivial vector space $V$, `scalarLinearEquiv K V` is injective. -/
theorem scalarLinearEquiv_injective [Nontrivial V] :
    Function.Injective (scalarLinearEquiv K V) := fun _ _ h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact Units.ext (smul_left_injective K hv (DFunLike.congr_fun h v))

/-- On a Hermitian space over a commutative star field, scaling by $u \in \mathrm{U}(K)$ is
unitary. -/
theorem isUnitary_scalarLinearEquiv_unitary [StarRing K] [Inner K V] [IsHermitianInner K V]
    (u : unitary K) : (scalarLinearEquiv K V (Unitary.toUnits u)).IsUnitary := fun x y ↦ by
  simp only [scalarLinearEquiv_apply, hermitianInner_smul_left, IsHermitianInner.inner_smul_right]
  rw [show ((Unitary.toUnits u : Kˣ) : K) = u.val from rfl,
    show u.val * (inner K x y * star u.val) = (u.val * star u.val) * inner K x y by ring,
    (Unitary.mem_iff.mp u.property).2, one_mul]

/-- Over a field $K$, $\det(\mathrm{scal}(c)) = c^{\mathrm{finrank}_K V}$. -/
@[simp] theorem det_scalarLinearEquiv (c : Kˣ) :
    LinearEquiv.det (scalarLinearEquiv K V c) = c ^ Module.finrank K V := by
  apply Units.ext; rw [LinearEquiv.coe_det, toLinearMap_scalarLinearEquiv, LinearMap.det_smul,
    LinearMap.det_id, mul_one, Units.val_pow_eq_pow_val]

/-- On finite-dimensional $V$ with $1 < \dim_K V$, no scalar homothety is a linear reflection. -/
theorem not_isReflection_scalarLinearEquiv_of_one_lt_finrank [FiniteDimensional K V]
    (hd : 1 < Module.finrank K V) (c : Kˣ) : ¬ (scalarLinearEquiv K V c).IsReflection := fun hr ↦ by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearEquiv.fixedSubmodule_ne_bot_of_isReflection hd hr)
  have hc : c = 1 := Units.ext <| smul_left_injective K hv0 <|
    (LinearMap.mem_fixedSubmodule_iff.mp hv).trans (one_smul K v).symm
  exact hr.ne_one (hc ▸ map_one _)
end ScalarLinearEquivField
end ComplexReflectionGroup

namespace LinearEquiv
section Collineation
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- $g$ is a *collineation reflection* if $c \cdot g$ reflects for some $c \in K^\times$. -/
def IsCollineationReflection (g : V ≃ₗ[K] V) : Prop :=
  ∃ c : Kˣ, (ComplexReflectionGroup.scalarLinearEquiv K V c * g).IsReflection

@[simp, grind =] theorem isCollineationReflection_iff {g : V ≃ₗ[K] V} :
    g.IsCollineationReflection ↔
      ∃ c : Kˣ, (ComplexReflectionGroup.scalarLinearEquiv K V c * g).IsReflection := Iff.rfl

/-- Every linear reflection is a collineation reflection (taking scalar $1$). -/
theorem IsReflection.isCollineationReflection {g : V ≃ₗ[K] V} (hg : g.IsReflection) :
    g.IsCollineationReflection := ⟨1, by simpa using hg⟩

/-- $g$ is a *hidden reflection* if it is a collineation reflection that is not a reflection. -/
def IsHiddenReflection (g : V ≃ₗ[K] V) : Prop := g.IsCollineationReflection ∧ ¬ g.IsReflection

@[simp, grind =] theorem isHiddenReflection_iff {g : V ≃ₗ[K] V} :
    g.IsHiddenReflection ↔ g.IsCollineationReflection ∧ ¬ g.IsReflection := Iff.rfl

/-- No linear reflection is a hidden reflection. -/
theorem IsReflection.not_isHiddenReflection {g : V ≃ₗ[K] V} (hg : g.IsReflection) :
    ¬ g.IsHiddenReflection := fun h ↦ h.2 hg
end Collineation
end LinearEquiv

namespace Subgroup
section MaximalReflections
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- The set of hidden reflections contained in $G \le \mathrm{GL}_K(V)$. -/
def hiddenReflections (G : Subgroup (V ≃ₗ[K] V)) : Set (V ≃ₗ[K] V) := {g ∈ G | g.IsHiddenReflection}

@[simp, grind =] theorem mem_hiddenReflections_iff {G : Subgroup (V ≃ₗ[K] V)} {g : V ≃ₗ[K] V} :
    g ∈ G.hiddenReflections ↔ g ∈ G ∧ g.IsHiddenReflection := Iff.rfl

/-- The sets $\mathcal{R}(G)$ and $\mathcal{R}_{\mathrm{hid}}(G)$ are disjoint. -/
theorem disjoint_reflections_hiddenReflections (G : Subgroup (V ≃ₗ[K] V)) :
    Disjoint G.reflections G.hiddenReflections :=
  Set.disjoint_left.mpr fun _ hr hhr ↦ hhr.2.2 hr.2
variable [StarRing K]
/-- The set $\mathcal{R}_{\max}(G)$ of maximal reflections associated to $G$. -/
def maximalReflections (G : Subgroup (V ≃ₗ[K] V)) : Set (V ≃ₗ[K] V) :=
  {r : V ≃ₗ[K] V | r.IsReflection ∧ (r ∈ G ∨ ((r : V →ₗ[K] V).fixedSubmodule ≠ ⊥ ∧
    ∃ g ∈ G, ∃ c : unitary K,
      r = ComplexReflectionGroup.scalarLinearEquiv K V (Unitary.toUnits c) * g))}

@[simp, grind =] theorem mem_maximalReflections_iff {G : Subgroup (V ≃ₗ[K] V)} {r : V ≃ₗ[K] V} :
    r ∈ G.maximalReflections ↔ r.IsReflection ∧ (r ∈ G ∨ ((r : V →ₗ[K] V).fixedSubmodule ≠ ⊥ ∧
      ∃ g ∈ G, ∃ c : unitary K,
        r = ComplexReflectionGroup.scalarLinearEquiv K V (Unitary.toUnits c) * g)) := Iff.rfl

/-- Every reflection in $G$ lies in $\mathcal{R}_{\max}(G)$. -/
theorem reflections_subset_maximalReflections (G : Subgroup (V ≃ₗ[K] V)) :
    G.reflections ⊆ G.maximalReflections := fun _ ⟨hrG, hr⟩ ↦ ⟨hr, Or.inl hrG⟩

/-- When $1 < \dim_K V < \infty$, $r \in \mathcal{R}_{\max}(G)$ iff $r$ is a unitary scalar
multiple of an element of $G$ that is a linear reflection. -/
theorem mem_maximalReflections_iff_of_one_lt_finrank [FiniteDimensional K V]
    (hd : 1 < Module.finrank K V) (G : Subgroup (V ≃ₗ[K] V)) (r : V ≃ₗ[K] V) :
    r ∈ G.maximalReflections ↔ r.IsReflection ∧ ∃ g ∈ G, ∃ c : unitary K,
      r = ComplexReflectionGroup.scalarLinearEquiv K V (Unitary.toUnits c) * g := by
  rw [mem_maximalReflections_iff]
  exact ⟨fun ⟨hr, h⟩ ↦ ⟨hr, h.elim (fun hrG ↦ ⟨r, hrG, 1, by simp⟩) And.right⟩,
    fun ⟨hr, h⟩ ↦ ⟨hr, Or.inr ⟨LinearEquiv.fixedSubmodule_ne_bot_of_isReflection hd hr, h⟩⟩⟩

/-- The maximal reflection overgroup $G^{\max} = \langle \mathcal{R}_{\max}(G) \rangle$. -/
def maximalReflectionGroup (G : Subgroup (V ≃ₗ[K] V)) : Subgroup (V ≃ₗ[K] V) :=
  closure G.maximalReflections

theorem maximalReflectionGroup_def (G : Subgroup (V ≃ₗ[K] V)) :
    G.maximalReflectionGroup = closure G.maximalReflections := rfl

/-- For every subgroup $G \le \mathrm{GL}_K(V)$, $G^{\max}$ is a reflection group. -/
theorem isReflectionGroup_maximalReflectionGroup (G : Subgroup (V ≃ₗ[K] V)) :
    G.maximalReflectionGroup.IsReflectionGroup :=
  isReflectionGroup_closure_of_forall_isReflection fun _ hr ↦ hr.1

/-- Every reflection group $G$ is contained in its maximal reflection overgroup $G^{\max}$. -/
theorem le_maximalReflectionGroup {G : Subgroup (V ≃ₗ[K] V)} (hG : G.IsReflectionGroup) :
    G ≤ G.maximalReflectionGroup :=
  hG.symm.trans_le (closure_mono G.reflections_subset_maximalReflections)

/-- A subgroup $G \le \mathrm{GL}_K(V)$ is a *maximal reflection group* if $G^{\max} = G$. -/
def IsMaximalReflectionGroup (G : Subgroup (V ≃ₗ[K] V)) : Prop := G.maximalReflectionGroup = G

@[simp, grind =] theorem isMaximalReflectionGroup_iff {G : Subgroup (V ≃ₗ[K] V)} :
    G.IsMaximalReflectionGroup ↔ G.maximalReflectionGroup = G := Iff.rfl

/-- Every maximal reflection group is in particular a reflection group. -/
theorem IsMaximalReflectionGroup.isReflectionGroup {G : Subgroup (V ≃ₗ[K] V)}
    (hG : G.IsMaximalReflectionGroup) : G.IsReflectionGroup :=
  hG ▸ G.isReflectionGroup_maximalReflectionGroup

private lemma exists_scalar_unitary_mul_of_mem_maximalReflectionGroup
    {G : Subgroup (V ≃ₗ[K] V)} {h : V ≃ₗ[K] V} (hh : h ∈ G.maximalReflectionGroup) :
    ∃ g ∈ G, ∃ c : unitary K,
      h = ComplexReflectionGroup.scalarLinearEquiv K V (Unitary.toUnits c) * g := by
  induction hh using closure_induction with
  | mem r hr => exact hr.2.elim (fun hrG ↦ ⟨r, hrG, 1, by simp⟩) And.right
  | one => exact ⟨1, G.one_mem, 1, by simp⟩
  | mul _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨g₁, hg₁, c₁, rfl⟩; rcases ih₂ with ⟨g₂, hg₂, c₂, rfl⟩
      exact ⟨g₁ * g₂, G.mul_mem hg₁ hg₂, c₁ * c₂, by
        rw [map_mul, map_mul, mul_assoc, ← mul_assoc g₁,
          (ComplexReflectionGroup.commute_scalarLinearEquiv (Unitary.toUnits c₂) g₁).symm.eq,
          mul_assoc, mul_assoc]⟩
  | inv _ _ ih =>
      rcases ih with ⟨g, hg, c, rfl⟩; exact ⟨g⁻¹, G.inv_mem hg, c⁻¹, by
        rw [mul_inv_rev, ← map_inv, ← map_inv,
          (ComplexReflectionGroup.commute_scalarLinearEquiv (Unitary.toUnits c⁻¹) g⁻¹).symm.eq]⟩

/-- For every subgroup $G \le \mathrm{GL}_K(V)$, $G^{\max}$ is a maximal reflection group. -/
theorem isMaximalReflectionGroup_maximalReflectionGroup (G : Subgroup (V ≃ₗ[K] V)) :
    G.maximalReflectionGroup.IsMaximalReflectionGroup := by
  refine le_antisymm ((closure_le _).mpr ?_)
    (le_maximalReflectionGroup G.isReflectionGroup_maximalReflectionGroup)
  rintro r ⟨hr, hrM | ⟨hbot, h, hhM, c₂, rfl⟩⟩
  · exact hrM
  · rcases exists_scalar_unitary_mul_of_mem_maximalReflectionGroup hhM with ⟨g, hg, c₁, rfl⟩
    exact subset_closure ⟨hr, Or.inr ⟨hbot, g, hg, c₂ * c₁, by rw [map_mul, map_mul, mul_assoc]⟩⟩

/-- Idempotence of `maximalReflectionGroup`: $(G^{\max})^{\max} = G^{\max}$ for all $G$. -/
@[simp] theorem maximalReflectionGroup_idem (G : Subgroup (V ≃ₗ[K] V)) :
    G.maximalReflectionGroup.maximalReflectionGroup = G.maximalReflectionGroup :=
  G.isMaximalReflectionGroup_maximalReflectionGroup

/-- The maximal reflection overgroup $\mathrm{GL}_K(V)^{\max}$ is a maximal reflection group. -/
theorem isMaximalReflectionGroup_maximalReflectionGroup_top :
    (⊤ : Subgroup (V ≃ₗ[K] V)).maximalReflectionGroup.IsMaximalReflectionGroup :=
  isMaximalReflectionGroup_maximalReflectionGroup ⊤

/-- The set of missing reflections $\mathcal{R}_{\max}(G) \setminus \mathcal{R}(G)$ of $G$. -/
def missingReflections (G : Subgroup (V ≃ₗ[K] V)) : Set (V ≃ₗ[K] V) :=
  G.maximalReflections \ G.reflections

@[simp, grind =] theorem mem_missingReflections_iff {G : Subgroup (V ≃ₗ[K] V)} {r : V ≃ₗ[K] V} :
    r ∈ G.missingReflections ↔ r ∈ G.maximalReflections ∧ r ∉ G.reflections := Iff.rfl

/-- The sets $\mathcal{R}(G)$ and $\mathcal{R}_{\mathrm{miss}}(G)$ are disjoint. -/
theorem disjoint_reflections_missingReflections (G : Subgroup (V ≃ₗ[K] V)) :
    Disjoint G.reflections G.missingReflections := disjoint_sdiff_self_right

/-- Partition $\mathcal{R}_{\max}(G) = \mathcal{R}(G) \cup \mathcal{R}_{\mathrm{miss}}(G)$. -/
theorem maximalReflections_eq_reflections_union_missingReflections (G : Subgroup (V ≃ₗ[K] V)) :
    G.maximalReflections = G.reflections ∪ G.missingReflections :=
  (Set.union_sdiff_cancel G.reflections_subset_maximalReflections).symm
end MaximalReflections
end Subgroup

namespace ComplexReflectionGroup
/-- Two vectors in `Fin 2 → α` are equal if they agree at coordinates $0$ and $1$. -/
theorem fin2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  funext <| Fin.forall_fin_two.mpr ⟨h0, h1⟩

private lemma zpow_eq_one_or_self {Γ : Type*} [Group Γ] {s : Γ} (hs : s * s = 1) (k : ℤ) :
    s ^ k = 1 ∨ s ^ k = s :=
  (Int.even_or_odd k).imp (fun ⟨m, hm⟩ ↦ by rw [hm, ← two_mul, zpow_mul, zpow_two, hs, one_zpow])
    fun ⟨m, hm⟩ ↦ by rw [hm, zpow_add, zpow_one, zpow_mul, zpow_two, hs, one_zpow, one_mul]
section DihedralDefs
variable (K : Type*) [DivisionRing K]
/-- The cyclic coordinate-shift reflection $S(v_0, v_1) = (v_1, v_0)$ on `Fin 2 → K`. -/
def shiftReflection : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) where
  toFun v i := if i = 0 then v 1 else v 0
  invFun v i := if i = 0 then v 1 else v 0
  map_add' _ _ := by ext i; dsimp; split_ifs <;> rfl
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> rfl
  left_inv _ := fin2_ext rfl rfl; right_inv _ := fin2_ext rfl rfl

@[simp, grind =] lemma shiftReflection_apply_zero (v : Fin 2 → K) :
    shiftReflection K v 0 = v 1 := rfl

@[simp, grind =] lemma shiftReflection_apply_one (v : Fin 2 → K) :
    shiftReflection K v 1 = v 0 := rfl

@[simp] theorem shiftReflection_mul_self : shiftReflection K * shiftReflection K = 1 :=
  LinearEquiv.ext fun _ ↦ fin2_ext rfl rfl

@[simp] theorem shiftReflection_inv : (shiftReflection K)⁻¹ = shiftReflection K :=
  inv_eq_of_mul_eq_one_right (shiftReflection_mul_self K)

/-- The sign-modulation reflection $\Omega(v_0, v_1) = (v_0, -v_1)$ on `Fin 2 → K`. -/
def modReflection : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) where
  toFun v i := if i = 0 then v 0 else -v 1
  invFun v i := if i = 0 then v 0 else -v 1
  map_add' _ _ := by ext i; dsimp; split_ifs <;> simp [neg_add_rev, add_comm]
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> simp
  left_inv v := fin2_ext rfl (neg_neg (v 1)); right_inv v := fin2_ext rfl (neg_neg (v 1))

@[simp, grind =] theorem modReflection_apply_zero (v : Fin 2 → K) : modReflection K v 0 = v 0 := rfl

@[simp, grind =] theorem modReflection_apply_one (v : Fin 2 → K) : modReflection K v 1 = -v 1 := rfl

@[simp] theorem modReflection_mul_self : modReflection K * modReflection K = 1 :=
  LinearEquiv.ext fun v ↦ fin2_ext rfl (neg_neg (v 1))

@[simp] theorem modReflection_inv : (modReflection K)⁻¹ = modReflection K :=
  inv_eq_of_mul_eq_one_right (modReflection_mul_self K)

/-- The rank-$2$ dihedral reflection group $G(2, 1, 2) = \langle S, \Omega \rangle$. -/
def dihedralG212 : Subgroup ((Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) :=
  Subgroup.closure {shiftReflection K, modReflection K}

theorem dihedralG212_def :
    dihedralG212 K = Subgroup.closure {shiftReflection K, modReflection K} := rfl

@[simp] theorem shiftReflection_mem_dihedralG212 : shiftReflection K ∈ dihedralG212 K :=
  Subgroup.subset_closure (by simp)

@[simp] theorem modReflection_mem_dihedralG212 : modReflection K ∈ dihedralG212 K :=
  Subgroup.subset_closure (by simp)

variable {K} in
@[simp] theorem dihedralG212_le_iff {H : Subgroup ((Fin 2 → K) ≃ₗ[K] (Fin 2 → K))} :
    dihedralG212 K ≤ H ↔ shiftReflection K ∈ H ∧ modReflection K ∈ H := by
  simp [dihedralG212, Set.insert_subset_iff]
end DihedralDefs
section DihedralComplexWitnesses
private lemma finrank_fin2_gt_one : 1 < Module.finrank ℂ (Fin 2 → ℂ) := by
  rw [Module.finrank_fin_fun]; decide

/-- On $\mathbb{C}^2$, `shiftReflection ℂ` equals the root reflection $r_{(1, -1), -1}$. -/
theorem shiftReflection_complex_eq_rootReflection :
    shiftReflection ℂ = rootReflection (![1, -1] : Fin 2 → ℂ) (-1 : ℂˣ) := by
  refine LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_ <;> simp [inner_fin_apply, Fin.sum_univ_two]

/-- On $\mathbb{C}^2$, `shiftReflection ℂ` is unitary. -/
theorem isUnitary_shiftReflection_complex : (shiftReflection ℂ).IsUnitary :=
  shiftReflection_complex_eq_rootReflection ▸ isUnitary_rootReflection_neg_one ![1, -1]

/-- On $\mathbb{C}^2$, `shiftReflection ℂ` is a linear reflection. -/
theorem isReflection_shiftReflection_complex : (shiftReflection ℂ).IsReflection :=
  shiftReflection_complex_eq_rootReflection ▸
    isReflection_rootReflection_neg_one (ne_of_apply_ne (· 0) one_ne_zero)

/-- On $\mathbb{C}^2$, `modReflection ℂ` is a linear reflection. -/
theorem isReflection_modReflection_complex : (modReflection ℂ).IsReflection := by
  have heq : modReflection ℂ = rootReflection (![0, 1] : Fin 2 → ℂ) (-1 : ℂˣ) := by
    refine LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_
    · simp [inner_fin_apply, Fin.sum_univ_two]
    · simp [inner_fin_apply, Fin.sum_univ_two]; ring
  exact heq ▸ isReflection_rootReflection_neg_one (ne_of_apply_ne (· 1) one_ne_zero)

/-- On $\mathbb{C}^2$, $-\mathrm{id}_{\mathbb{C}^2}$ is not a linear reflection. -/
theorem not_isReflection_scalarLinearEquiv_neg_one_fin2 :
    ¬ (scalarLinearEquiv ℂ (Fin 2 → ℂ) (-1 : ℂˣ)).IsReflection :=
  not_isReflection_scalarLinearEquiv_of_one_lt_finrank finrank_fin2_gt_one (-1)

/-- Positive witness for `IsReflectionGroup`: `dihedralG212 ℂ` is a reflection group. -/
theorem isReflectionGroup_dihedralG212 : (dihedralG212 ℂ).IsReflectionGroup :=
  Subgroup.isReflectionGroup_closure_of_forall_isReflection <| by
    rintro _ (rfl | rfl); exacts [isReflection_shiftReflection_complex,
      isReflection_modReflection_complex]

/-- Negative witness for `IsReflectionGroup`: the scalar subgroup of $\mathrm{GL}_2(\mathbb{C})$
is nontrivial and not a reflection group. -/
theorem not_isReflectionGroup_range_scalarLinearEquiv_fin2 :
    (scalarLinearEquiv ℂ (Fin 2 → ℂ)).range ≠ ⊥ ∧
      ¬ (scalarLinearEquiv ℂ (Fin 2 → ℂ)).range.IsReflectionGroup := by
  have hrefl : (scalarLinearEquiv ℂ (Fin 2 → ℂ)).range.reflections = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro _ ⟨⟨c, rfl⟩, hr⟩
    exact not_isReflection_scalarLinearEquiv_of_one_lt_finrank finrank_fin2_gt_one c hr
  have hne : (scalarLinearEquiv ℂ (Fin 2 → ℂ)).range ≠ ⊥ := fun hbot ↦ by
    have hmem : scalarLinearEquiv ℂ (Fin 2 → ℂ) (-1) ∈ (⊥ : Subgroup _) := hbot ▸ ⟨-1, rfl⟩
    exact ne_of_apply_ne (fun f ↦ f ![1, 0] 0) (by norm_num) (Subgroup.mem_bot.mp hmem)
  exact ⟨hne, fun hG ↦ hne <| by
    rwa [Subgroup.isReflectionGroup_iff, Subgroup.reflectionSubgroup_def, hrefl,
      Subgroup.closure_empty, eq_comm] at hG⟩

/-- Positive witness for `IsNormalIn`: the scalar subgroup of $\mathrm{GL}_2(\mathbb{C})$ is
nontrivial, proper, and normal in $\top$. -/
theorem isNormalIn_range_scalarLinearEquiv_top_fin2 :
    (scalarLinearEquiv ℂ (Fin 2 → ℂ)).range ≠ ⊥ ∧ (scalarLinearEquiv ℂ (Fin 2 → ℂ)).range ≠ ⊤ ∧
      (scalarLinearEquiv ℂ (Fin 2 → ℂ)).range.IsNormalIn ⊤ := by
  refine ⟨not_isReflectionGroup_range_scalarLinearEquiv_fin2.1, fun htop ↦ ?_, le_top, ?_⟩
  · rcases htop.symm ▸ Subgroup.mem_top (shiftReflection ℂ) with ⟨c, hc⟩
    exact not_isReflection_scalarLinearEquiv_of_one_lt_finrank finrank_fin2_gt_one c
      (hc.symm ▸ isReflection_shiftReflection_complex)
  · rintro g - _ ⟨c, rfl⟩
    exact ⟨c, by rw [(commute_scalarLinearEquiv c g).symm.eq, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- Negative witness for `IsNormalIn`: $\langle S \rangle$ is not normal in `dihedralG212 ℂ`. -/
theorem not_isNormalIn_zpowers_shiftReflection_dihedralG212 :
    ¬ (Subgroup.zpowers (shiftReflection ℂ)).IsNormalIn (dihedralG212 ℂ) := by
  intro ⟨_, hnorm⟩
  rcases Subgroup.mem_zpowers_iff.mp (hnorm (modReflection ℂ) (modReflection_mem_dihedralG212 ℂ)
    (shiftReflection ℂ) (Subgroup.mem_zpowers _)) with ⟨k, hk⟩
  rcases zpow_eq_one_or_self (shiftReflection_mul_self ℂ) k with hpow | hpow <;> rw [hpow] at hk
  · have hv := congr_fun (DFunLike.congr_fun hk ![1, 0]) 1; simp [modReflection_inv] at hv
  · have hv := congr_fun (DFunLike.congr_fun hk ![1, 0]) 1
    simp [modReflection_inv] at hv; norm_num at hv

/-- Positive witness for `IsCollineationReflection`: `shiftReflection ℂ` is a collineation
reflection. -/
theorem isCollineationReflection_shiftReflection : (shiftReflection ℂ).IsCollineationReflection :=
  isReflection_shiftReflection_complex.isCollineationReflection

/-- Negative witness for `IsCollineationReflection`: $\mathrm{id}_{\mathbb{C}^2}$ is not a
collineation reflection. -/
theorem not_isCollineationReflection_one_fin2 :
    ¬ (1 : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)).IsCollineationReflection := fun ⟨c, hr⟩ ↦
  not_isReflection_scalarLinearEquiv_of_one_lt_finrank finrank_fin2_gt_one c
    (mul_one (scalarLinearEquiv ℂ (Fin 2 → ℂ) c) ▸ hr)

/-- Positive witness for `IsHiddenReflection`: $i \cdot S \in \mathrm{GL}_2(\mathbb{C})$. -/
theorem isHiddenReflection_scalarLinearEquiv_I_mul_shiftReflection :
    (scalarLinearEquiv ℂ (Fin 2 → ℂ) (Units.mk0 Complex.I Complex.I_ne_zero) *
      shiftReflection ℂ).IsHiddenReflection := by
  let uI : unitary ℂ := ⟨Complex.I, by simp [Unitary.mem_iff]⟩
  have huI : Unitary.toUnits uI = Units.mk0 Complex.I Complex.I_ne_zero := Units.ext rfl
  refine ⟨⟨(Units.mk0 Complex.I Complex.I_ne_zero)⁻¹, ?_⟩, fun hr ↦ ?_⟩
  · rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact isReflection_shiftReflection_complex
  · refine det_ne_one_of_isUnitary_of_isReflection
      ((huI ▸ isUnitary_scalarLinearEquiv_unitary uI).mul isUnitary_shiftReflection_complex) hr ?_
    rw [map_mul, det_scalarLinearEquiv, Module.finrank_fin_fun,
      shiftReflection_complex_eq_rootReflection,
      det_rootReflection (ne_of_apply_ne (· 0) one_ne_zero)]; ext; simp

/-- Negative witness for `IsHiddenReflection`: `shiftReflection ℂ` is not a hidden reflection. -/
theorem not_isHiddenReflection_shiftReflection : ¬ (shiftReflection ℂ).IsHiddenReflection :=
  isReflection_shiftReflection_complex.not_isHiddenReflection

/-- Non-triviality witness: $\mathrm{GL}_2(\mathbb{C})^{\max} \neq \bot$. -/
theorem maximalReflectionGroup_top_fin2_ne_bot :
    (⊤ : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))).maximalReflectionGroup ≠ ⊥ := fun hbot ↦
  isReflection_shiftReflection_complex.ne_one <| Subgroup.mem_bot.mp <| hbot ▸
    Subgroup.subset_closure ⟨isReflection_shiftReflection_complex, Or.inl (Subgroup.mem_top _)⟩

/-- Negative witness for `IsMaximalReflectionGroup`: $\langle S \rangle$ is not maximal. -/
theorem not_isMaximalReflectionGroup_zpowers_shiftReflection :
    ¬ (Subgroup.zpowers (shiftReflection ℂ)).IsMaximalReflectionGroup := fun hmax ↦ by
  let a : Fin 2 → ℂ := ![1, 1]; have ha : a ≠ 0 := ne_of_apply_ne (· 0) one_ne_zero
  have hr : (rootReflection a (-1 : ℂˣ)).IsReflection := isReflection_rootReflection_neg_one ha
  have heq : rootReflection a (-1 : ℂˣ) =
      scalarLinearEquiv ℂ (Fin 2 → ℂ) (Unitary.toUnits (-1 : unitary ℂ)) * shiftReflection ℂ := by
    rw [show Unitary.toUnits (-1 : unitary ℂ) = (-1 : ℂˣ) from Units.ext rfl]
    refine LinearEquiv.ext fun v ↦ fin2_ext ?_ ?_ <;>
      simp [a, inner_fin_apply, Fin.sum_univ_two]
  have hmem : rootReflection a (-1 : ℂˣ) ∈ Subgroup.zpowers (shiftReflection ℂ) :=
    hmax ▸ Subgroup.subset_closure ⟨hr, Or.inr ⟨LinearEquiv.fixedSubmodule_ne_bot_of_isReflection
      finrank_fin2_gt_one hr, shiftReflection ℂ, Subgroup.mem_zpowers _, -1, heq⟩⟩
  rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
  rcases zpow_eq_one_or_self (shiftReflection_mul_self ℂ) k with hpow | hpow <;> rw [hpow] at hk
  · exact hr.ne_one hk.symm
  · have hv := congr_fun (DFunLike.congr_fun hk ![1, 0]) 1
    simp [a, inner_fin_apply, Fin.sum_univ_two] at hv; norm_num at hv
end DihedralComplexWitnesses
end ComplexReflectionGroup
end
