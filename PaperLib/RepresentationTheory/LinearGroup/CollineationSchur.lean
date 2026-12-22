module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Invariant Subspaces, Irreducible Linear Groups, Collineation Quotients, and Schur's Lemma

Let $V$ be a module over a semiring or commutative semiring $K$, and let
$G \le \mathrm{GL}_K(V)$ (`Subgroup (V ≃ₗ[K] V)`) be a subgroup of $K$-linear automorphisms of $V$.
This module develops $G$-invariant submodules (`Submodule.IsInvariant`), irreducible linear groups
(`Subgroup.IsIrreducibleLinearGroup`), the ambient and subgroup-restricted central scalar subgroups
(`LinearEquiv.ambientScalarSubgroup`, `Subgroup.scalarSubgroup`) built on
`DistribMulAction.toModuleAut`, the projective collineation homomorphism and collineation group
(`Subgroup.collineationHom`, `Subgroup.restrictedCollineationHom`, `Subgroup.collineationSubgroup`),
the canonical quotient isomorphism $G / G_{\mathrm{scal}} \simeq G_{\mathrm{coll}}$, Schur's lemma
identifying $G_{\mathrm{scal}} = Z(G)$ for irreducible linear groups on finite-dimensional vector
spaces over algebraically closed fields, and dihedral reflection witnesses on $\mathbb{C}^2$.

## Main declarations

* `Submodule.IsInvariant`, `Subgroup.IsIrreducibleLinearGroup`: $G$-invariant submodules and
  irreducible linear subgroups $G \le \mathrm{GL}_K(V)$ over an arbitrary semiring $K$.
* `LinearEquiv.ambientScalarSubgroup`, `Subgroup.scalarSubgroup`: the ambient scalar subgroup
  $\{c \cdot \mathrm{id}_V \mid c \in K^\times\} \le \mathrm{GL}_K(V)$ via
  `DistribMulAction.toModuleAut` and its pullback $G_{\mathrm{scal}} \le G$.
* `Subgroup.collineationHom`, `Subgroup.restrictedCollineationHom`, `Subgroup.collineationSubgroup`:
  the collineation action of $\mathrm{GL}_K(V)$ and $G$ by order automorphisms on `Submodule K V`.
* `LinearEquiv.mem_ambientScalarSubgroup_iff_forall_span_singleton`,
  `LinearEquiv.ambientScalarSubgroup_eq_ker_collineationHom`,
  `Subgroup.scalarSubgroup_eq_ker_restrictedCollineationHom`,
  `Subgroup.quotientScalarSubgroupMulEquivCollineationSubgroup`,
  `Subgroup.natCard_eq_natCard_collineationSubgroup_mul_scalarSubgroup`: characterization of scalar
  automorphisms as line-preserving automorphisms over a field, identification of the collineation
  kernel, and the first isomorphism $G / G_{\mathrm{scal}} \simeq* G_{\mathrm{coll}}$.
* `Subgroup.eigenspace_isInvariant_of_commute`,
  `Subgroup.eq_toModuleAut_of_isIrreducibleLinearGroup_of_hasEigenvalue`,
  `Subgroup.scalarSubgroup_eq_center_of_isIrreducibleLinearGroup`,
  `Subgroup.natCard_eq_natCard_collineationSubgroup_mul_center`: Schur's lemma identifying
  $G_{\mathrm{scal}} = Z(G)$ for irreducible linear groups over algebraically closed fields.
* `LinearEquiv.coordSwapFinTwo`, `LinearEquiv.signReflectFinTwo`,
  `Subgroup.dihedralFinTwo`, `Subgroup.isIrreducibleLinearGroup_dihedralFinTwo`,
  `Subgroup.not_isIrreducibleLinearGroup_closure_signReflectFinTwo`: dihedral reflection witnesses
  on $\mathrm{Fin}\,2 \to \mathbb{C}$.
-/

@[expose] public section

section Semiring

variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

/-- For a subgroup $G \le \mathrm{GL}_K(V)$ of $K$-linear automorphisms of a $K$-module $V$ over a
semiring $K$, a submodule $W \le V$ is $G$-invariant (`Submodule.IsInvariant`) if $g(w) \in W$ for
all $g \in G$ and $w \in W$. -/
def Submodule.IsInvariant (G : Subgroup (V ≃ₗ[K] V)) (W : Submodule K V) : Prop :=
  ∀ g ∈ G, ∀ w ∈ W, g w ∈ W

lemma Submodule.isInvariant_def (G : Subgroup (V ≃ₗ[K] V)) (W : Submodule K V) :
    W.IsInvariant G ↔ ∀ g ∈ G, ∀ w ∈ W, g w ∈ W :=
  Iff.rfl

@[simp, grind =]
lemma Submodule.isInvariant_iff {G : Subgroup (V ≃ₗ[K] V)} {W : Submodule K V} :
    W.IsInvariant G ↔ ∀ g ∈ G, ∀ w ∈ W, g w ∈ W :=
  Iff.rfl

/-- The bottom submodule $\bot \le V$ is $G$-invariant for any subgroup $G \le \mathrm{GL}_K(V)$. -/
theorem Submodule.isInvariant_bot (G : Subgroup (V ≃ₗ[K] V)) :
    (⊥ : Submodule K V).IsInvariant G := by
  intro g _ w hw
  rw [Submodule.mem_bot] at hw ⊢
  rw [hw, map_zero]

/-- The top submodule $\top \le V$ is $G$-invariant for any subgroup $G \le \mathrm{GL}_K(V)$. -/
theorem Submodule.isInvariant_top (G : Subgroup (V ≃ₗ[K] V)) :
    (⊤ : Submodule K V).IsInvariant G :=
  fun _ _ _ _ ↦ Submodule.mem_top

/-- Antitonicity of `Submodule.IsInvariant`: if $H \le G$ and $W$ is $G$-invariant, then $W$ is
$H$-invariant. -/
theorem Submodule.IsInvariant.anti {H G : Subgroup (V ≃ₗ[K] V)} (h : H ≤ G)
    {W : Submodule K V} (hW : W.IsInvariant G) : W.IsInvariant H :=
  fun g hg ↦ hW g (h hg)

/-- A subgroup $G \le \mathrm{GL}_K(V)$ over a semiring $K$ is an irreducible linear group on $V$
if $V$ is nontrivial and every $G$-invariant submodule $W \le V$ satisfies $W = \bot$ or
$W = \top$. -/
def Subgroup.IsIrreducibleLinearGroup (G : Subgroup (V ≃ₗ[K] V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule K V, W.IsInvariant G → W = ⊥ ∨ W = ⊤

lemma Subgroup.isIrreducibleLinearGroup_def (G : Subgroup (V ≃ₗ[K] V)) :
    G.IsIrreducibleLinearGroup ↔
      Nontrivial V ∧ ∀ W : Submodule K V, W.IsInvariant G → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

@[simp, grind =]
lemma Subgroup.isIrreducibleLinearGroup_iff {G : Subgroup (V ≃ₗ[K] V)} :
    G.IsIrreducibleLinearGroup ↔
      Nontrivial V ∧ ∀ W : Submodule K V, W.IsInvariant G → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

/-- Upward persistence of irreducibility: if $H \le G$ and $H$ is an irreducible linear group on
$V$, then $G$ is also an irreducible linear group on $V$. -/
theorem Subgroup.IsIrreducibleLinearGroup.mono {H G : Subgroup (V ≃ₗ[K] V)} (h : H ≤ G)
    (hH : H.IsIrreducibleLinearGroup) : G.IsIrreducibleLinearGroup :=
  ⟨hH.1, fun W hW ↦ hH.2 W (hW.anti h)⟩

/-- The collineation homomorphism $\mathrm{GL}_K(V) \to \mathrm{Perm}(\mathrm{Submodule}_K(V))$
over a semiring $K$, sending each linear equivalence $g$ to the order automorphism
$W \mapsto W.\mathrm{map}\,g$ of the submodule lattice. -/
def Subgroup.collineationHom : (V ≃ₗ[K] V) →* Equiv.Perm (Submodule K V) where
  toFun g := (Submodule.orderIsoMapComap g).toEquiv
  map_one' := by
    ext W x
    exact SetLike.ext_iff.mp (Submodule.map_id W) x
  map_mul' g₁ g₂ := by
    ext W x
    exact SetLike.ext_iff.mp (Submodule.map_comp g₂.toLinearMap g₁.toLinearMap W) x

lemma Subgroup.collineationHom_def (g : V ≃ₗ[K] V) :
    Subgroup.collineationHom g = (Submodule.orderIsoMapComap g).toEquiv :=
  rfl

@[simp, grind =]
lemma Subgroup.collineationHom_apply (g : V ≃ₗ[K] V) (W : Submodule K V) :
    Subgroup.collineationHom g W = W.map g.toLinearMap :=
  rfl

/-- Restriction of `Subgroup.collineationHom` to a subgroup $G \le \mathrm{GL}_K(V)$. -/
def Subgroup.restrictedCollineationHom (G : Subgroup (V ≃ₗ[K] V)) :
    G →* Equiv.Perm (Submodule K V) :=
  Subgroup.collineationHom.comp G.subtype

lemma Subgroup.restrictedCollineationHom_def (G : Subgroup (V ≃ₗ[K] V)) :
    G.restrictedCollineationHom = Subgroup.collineationHom.comp G.subtype :=
  rfl

@[simp, grind =]
lemma Subgroup.restrictedCollineationHom_apply (G : Subgroup (V ≃ₗ[K] V)) (g : G) :
    G.restrictedCollineationHom g = Subgroup.collineationHom g.val :=
  rfl

/-- The collineation group $G_{\mathrm{coll}} \le \mathrm{Perm}(\mathrm{Submodule}_K(V))$ of a
subgroup $G \le \mathrm{GL}_K(V)$ over a semiring $K$, defined as the image of $G$ under
`Subgroup.collineationHom`. -/
def Subgroup.collineationSubgroup (G : Subgroup (V ≃ₗ[K] V)) :
    Subgroup (Equiv.Perm (Submodule K V)) :=
  G.map Subgroup.collineationHom

lemma Subgroup.collineationSubgroup_def (G : Subgroup (V ≃ₗ[K] V)) :
    G.collineationSubgroup = G.map Subgroup.collineationHom :=
  rfl

@[simp, grind =]
lemma Subgroup.mem_collineationSubgroup_iff {G : Subgroup (V ≃ₗ[K] V)}
    {σ : Equiv.Perm (Submodule K V)} :
    σ ∈ G.collineationSubgroup ↔ ∃ g ∈ G, Subgroup.collineationHom g = σ :=
  Subgroup.mem_map

/-- The range of `Subgroup.restrictedCollineationHom` coincides with
`Subgroup.collineationSubgroup`. -/
@[simp, grind =]
theorem Subgroup.range_restrictedCollineationHom (G : Subgroup (V ≃ₗ[K] V)) :
    G.restrictedCollineationHom.range = G.collineationSubgroup := by
  rw [Subgroup.restrictedCollineationHom_def, Subgroup.collineationSubgroup_def,
    MonoidHom.range_comp, Subgroup.range_subtype]

/-- Monotonicity of `Subgroup.collineationSubgroup`: if $H \le G$, then
$H_{\mathrm{coll}} \le G_{\mathrm{coll}}$. -/
theorem Subgroup.collineationSubgroup_mono {H G : Subgroup (V ≃ₗ[K] V)} (h : H ≤ G) :
    H.collineationSubgroup ≤ G.collineationSubgroup :=
  Subgroup.map_mono h

end Semiring

section CommSemiring

variable {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]

variable (K V) in
/-- The ambient subgroup $\{c \cdot \mathrm{id}_V \mid c \in K^\times\} \le \mathrm{GL}_K(V)$ of
invertible scalar automorphisms of a $K$-module $V$ over a commutative semiring $K$, defined as the
range of `DistribMulAction.toModuleAut K V`. -/
def LinearEquiv.ambientScalarSubgroup : Subgroup (V ≃ₗ[K] V) :=
  (DistribMulAction.toModuleAut K V (S := Kˣ)).range

variable (K V) in
lemma LinearEquiv.ambientScalarSubgroup_def :
    LinearEquiv.ambientScalarSubgroup K V = (DistribMulAction.toModuleAut K V (S := Kˣ)).range :=
  rfl

@[simp, grind =]
lemma LinearEquiv.mem_ambientScalarSubgroup_iff {g : V ≃ₗ[K] V} :
    g ∈ LinearEquiv.ambientScalarSubgroup K V ↔ ∃ c : Kˣ, DistribMulAction.toModuleAut K V c = g :=
  Iff.rfl

/-- For a subgroup $G \le \mathrm{GL}_K(V)$ over a commutative semiring $K$, the scalar subgroup
$G_{\mathrm{scal}} \le G$ is the pullback of `LinearEquiv.ambientScalarSubgroup K V` along the
subgroup inclusion of $G$. -/
def Subgroup.scalarSubgroup (G : Subgroup (V ≃ₗ[K] V)) : Subgroup G :=
  (LinearEquiv.ambientScalarSubgroup K V).subgroupOf G

lemma Subgroup.scalarSubgroup_def (G : Subgroup (V ≃ₗ[K] V)) :
    G.scalarSubgroup = (LinearEquiv.ambientScalarSubgroup K V).subgroupOf G :=
  rfl

@[simp, grind =]
lemma Subgroup.mem_scalarSubgroup_iff {G : Subgroup (V ≃ₗ[K] V)} {g : G} :
    g ∈ G.scalarSubgroup ↔ ∃ c : Kˣ, DistribMulAction.toModuleAut K V c = g.val :=
  Iff.rfl

/-- Every invertible scalar linear equivalence $c \cdot \mathrm{id}_V$ ($c \in K^\times$) acts
trivially on the submodule lattice `Submodule K V`. -/
@[simp, grind =]
theorem Subgroup.collineationHom_toLinearEquiv (c : Kˣ) :
    Subgroup.collineationHom (DistribMulAction.toLinearEquiv K V c) = 1 := by
  ext W x
  simp only [Subgroup.collineationHom_apply, Equiv.Perm.coe_one, id_eq, Submodule.mem_map,
    LinearEquiv.coe_toLinearMap, DistribMulAction.toLinearEquiv_apply, Units.smul_def]
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact W.smul_mem (c : K) hy,
    fun hx ↦ ⟨((c⁻¹ : Kˣ) : K) • x, W.smul_mem _ hx, by simp [smul_smul]⟩⟩

/-- Every invertible scalar automorphism $c \cdot \mathrm{id}_V$ ($c \in K^\times$) acts trivially
on the submodule lattice `Submodule K V`. -/
@[grind =]
theorem Subgroup.collineationHom_toModuleAut (c : Kˣ) :
    Subgroup.collineationHom (DistribMulAction.toModuleAut K V c) = 1 :=
  Subgroup.collineationHom_toLinearEquiv c

/-- Left-multiplying $g \in \mathrm{GL}_K(V)$ by an invertible scalar automorphism leaves
`Subgroup.collineationHom` unchanged. -/
@[grind =]
theorem Subgroup.collineationHom_toModuleAut_mul (c : Kˣ) (g : V ≃ₗ[K] V) :
    Subgroup.collineationHom (DistribMulAction.toModuleAut K V c * g) =
      Subgroup.collineationHom g := by
  rw [map_mul, Subgroup.collineationHom_toModuleAut, one_mul]

/-- Every scalar automorphism in $G$ commutes with all elements of $G$, so
$G_{\mathrm{scal}} \le Z(G)$. -/
theorem Subgroup.scalarSubgroup_le_center (G : Subgroup (V ≃ₗ[K] V)) :
    G.scalarSubgroup ≤ Subgroup.center G := by
  intro g hg
  rcases Subgroup.mem_scalarSubgroup_iff.mp hg with ⟨c, hc⟩
  refine Subgroup.mem_center_iff.mpr fun h ↦ Subtype.ext <| LinearEquiv.ext fun x ↦ ?_
  change (h.val * g.val) x = (g.val * h.val) x
  rw [← hc]
  simp [mul_apply_eq_comp, Units.smul_def]

namespace Subgroup

/-- For any subgroup $G \le \mathrm{GL}_K(V)$ over a commutative semiring $K$, the scalar subgroup
`G.scalarSubgroup` is normal in $G$. -/
instance instNormalScalarSubgroup (G : Subgroup (V ≃ₗ[K] V)) :
    G.scalarSubgroup.Normal :=
  Subgroup.normal_of_le_center (Subgroup.scalarSubgroup_le_center G)

end Subgroup

end CommSemiring

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field $K$, if $g \in \mathrm{GL}_K(V)$ stabilizes every one-dimensional line
$K \cdot v$ ($v \neq 0$) and satisfies $g(a) = c \cdot a$ for $a \neq 0$, then $g(x) = c \cdot x$
for every $x \notin K \cdot a$. -/
theorem LinearEquiv.apply_eq_smul_of_notMem_span_singleton
    {g : V ≃ₗ[K] V} (h : ∀ v : V, v ≠ 0 → (K ∙ v).map g.toLinearMap = K ∙ v)
    {a x : V} {c : K} (ha : a ≠ 0) (hca : c • a = g a) (hx_span : x ∉ (K ∙ a)) :
    g x = c • x := by
  have hx0 : x ≠ 0 := fun h0 ↦ hx_span (h0 ▸ (K ∙ a).zero_mem)
  have hax0 : a + x ≠ 0 := by
    intro hax
    apply hx_span
    have hxeq : x = (-1 : K) • a := by
      rw [neg_one_smul, ← add_eq_zero_iff_eq_neg.mp (add_comm a x ▸ hax)]
    exact hxeq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  have hgx_mem : g x ∈ (K ∙ x) :=
    h x hx0 ▸ Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self x)
  have hgax_mem : g (a + x) ∈ (K ∙ (a + x)) :=
    h (a + x) hax0 ▸ Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self (a + x))
  obtain ⟨cx, hcx⟩ := Submodule.mem_span_singleton.mp hgx_mem
  obtain ⟨cax, hcax⟩ := Submodule.mem_span_singleton.mp hgax_mem
  have hlin : (c - cax) • a + (cx - cax) • x = 0 := by
    calc (c - cax) • a + (cx - cax) • x = (c • a + cx • x) - cax • (a + x) := by
          rw [sub_smul, sub_smul, smul_add]; abel
      _ = (g a + g x) - g (a + x) := by rw [hca, hcx, hcax]
      _ = 0 := by rw [← map_add, sub_self]
  have hcx_eq : cx = cax := by
    by_contra hne
    have hsub : cx - cax ≠ 0 := sub_ne_zero.mpr hne
    apply hx_span
    rw [Submodule.mem_span_singleton]
    refine ⟨-(cx - cax)⁻¹ * (c - cax), ?_⟩
    have h1 : (cx - cax) • x = -((c - cax) • a) :=
      add_eq_zero_iff_eq_neg.mp (add_comm ((c - cax) • a) _ ▸ hlin)
    simpa [smul_smul, hsub] using (congrArg (fun v : V ↦ (cx - cax)⁻¹ • v) h1).symm
  subst hcx_eq
  rw [sub_self, zero_smul, add_zero, smul_eq_zero] at hlin
  rw [← hcx, sub_eq_zero.mp (hlin.resolve_right ha)]

/-- Over a field $K$, any linear automorphism $g \in \mathrm{GL}_K(V)$ preserving every
one-dimensional subspace $K \cdot a$ ($a \neq 0$) arises from `DistribMulAction.toModuleAut K V`
for some $c \in K^\times$. -/
theorem LinearEquiv.exists_toModuleAut_of_forall_span_singleton
    {g : V ≃ₗ[K] V} (h : ∀ a : V, a ≠ 0 → (K ∙ a).map g.toLinearMap = K ∙ a) :
    ∃ c : Kˣ, g = DistribMulAction.toModuleAut K V c := by
  by_cases hV : ∃ a : V, a ≠ 0
  · obtain ⟨a, ha⟩ := hV
    have hga_mem : g a ∈ (K ∙ a) :=
      h a ha ▸ Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self a)
    obtain ⟨c, hca⟩ := Submodule.mem_span_singleton.mp hga_mem
    have hc0 : c ≠ 0 := by rintro rfl; exact ha (g.injective (by simpa using hca.symm))
    refine ⟨Units.mk0 c hc0, ?_⟩
    ext x
    simp only [DistribMulAction.toModuleAut_apply, DistribMulAction.toLinearEquiv_apply,
      Units.smul_def, Units.val_mk0]
    by_cases hx_span : x ∈ (K ∙ a)
    · obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
      rw [map_smul, ← hca, smul_comm]
    · exact LinearEquiv.apply_eq_smul_of_notMem_span_singleton h ha hca hx_span
  · push Not at hV
    refine ⟨1, ?_⟩
    ext x
    rw [hV x, map_zero, map_zero]

/-- Over a field $K$, a linear automorphism $g \in \mathrm{GL}_K(V)$ belongs to
`LinearEquiv.ambientScalarSubgroup K V` if and only if $g$ preserves every one-dimensional line
$K \cdot a$ ($a \neq 0$). -/
theorem LinearEquiv.mem_ambientScalarSubgroup_iff_forall_span_singleton {g : V ≃ₗ[K] V} :
    g ∈ LinearEquiv.ambientScalarSubgroup K V ↔
      ∀ a : V, a ≠ 0 → (K ∙ a).map g.toLinearMap = K ∙ a := by
  rw [LinearEquiv.mem_ambientScalarSubgroup_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨c, rfl⟩ a _
    exact Equiv.Perm.ext_iff.mp (Subgroup.collineationHom_toModuleAut c) (K ∙ a)
  · obtain ⟨c, hc⟩ := LinearEquiv.exists_toModuleAut_of_forall_span_singleton h
    exact ⟨c, hc.symm⟩

/-- Over a field $K$, $g \in \mathrm{GL}_K(V)$ lies in the kernel of `Subgroup.collineationHom`
if and only if $g$ is an invertible scalar automorphism. -/
theorem Subgroup.mem_ker_collineationHom_iff (g : V ≃ₗ[K] V) :
    g ∈ Subgroup.collineationHom.ker ↔ ∃ c : Kˣ, g = DistribMulAction.toModuleAut K V c := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun h ↦ LinearEquiv.exists_toModuleAut_of_forall_span_singleton
    (fun a _ ↦ Equiv.Perm.ext_iff.mp h (K ∙ a)), ?_⟩
  rintro ⟨c, rfl⟩
  exact Subgroup.collineationHom_toModuleAut c

/-- Over a field $K$, `LinearEquiv.ambientScalarSubgroup K V` equals the kernel of
`Subgroup.collineationHom`. -/
theorem LinearEquiv.ambientScalarSubgroup_eq_ker_collineationHom :
    LinearEquiv.ambientScalarSubgroup K V = Subgroup.collineationHom.ker := by
  ext g
  rw [LinearEquiv.mem_ambientScalarSubgroup_iff, Subgroup.mem_ker_collineationHom_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- Over a field $K$, for any subgroup $G \le \mathrm{GL}_K(V)$, `G.scalarSubgroup` equals the
kernel of `G.restrictedCollineationHom`. -/
theorem Subgroup.scalarSubgroup_eq_ker_restrictedCollineationHom (G : Subgroup (V ≃ₗ[K] V)) :
    G.scalarSubgroup = G.restrictedCollineationHom.ker := by
  ext g
  rw [Subgroup.mem_scalarSubgroup_iff, MonoidHom.mem_ker, Subgroup.restrictedCollineationHom_apply,
    ← MonoidHom.mem_ker, Subgroup.mem_ker_collineationHom_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- Canonical group isomorphism $G / G_{\mathrm{scal}} \simeq* G_{\mathrm{coll}}$ over a field $K$
induced by the first isomorphism theorem applied to `G.restrictedCollineationHom`. -/
noncomputable def Subgroup.quotientScalarSubgroupMulEquivCollineationSubgroup
    (G : Subgroup (V ≃ₗ[K] V)) : (G ⧸ G.scalarSubgroup) ≃* G.collineationSubgroup :=
  (QuotientGroup.quotientMulEquivOfEq
    (Subgroup.scalarSubgroup_eq_ker_restrictedCollineationHom G)).trans
    ((QuotientGroup.quotientKerEquivRange G.restrictedCollineationHom).trans
      (MulEquiv.subgroupCongr (Subgroup.range_restrictedCollineationHom G)))

lemma Subgroup.quotientScalarSubgroupMulEquivCollineationSubgroup_def
    (G : Subgroup (V ≃ₗ[K] V)) :
    G.quotientScalarSubgroupMulEquivCollineationSubgroup =
      (QuotientGroup.quotientMulEquivOfEq
        (Subgroup.scalarSubgroup_eq_ker_restrictedCollineationHom G)).trans
        ((QuotientGroup.quotientKerEquivRange G.restrictedCollineationHom).trans
          (MulEquiv.subgroupCongr (Subgroup.range_restrictedCollineationHom G))) :=
  rfl

@[simp, grind =]
lemma Subgroup.coe_quotientScalarSubgroupMulEquivCollineationSubgroup_mk
    (G : Subgroup (V ≃ₗ[K] V)) (g : G) :
    (G.quotientScalarSubgroupMulEquivCollineationSubgroup
      (QuotientGroup.mk g) : Equiv.Perm (Submodule K V)) =
      Subgroup.collineationHom g.val :=
  rfl

@[simp, grind =]
lemma Subgroup.quotientScalarSubgroupMulEquivCollineationSubgroup_symm_apply
    (G : Subgroup (V ≃ₗ[K] V)) (g : G) :
    G.quotientScalarSubgroupMulEquivCollineationSubgroup.symm
      ⟨Subgroup.collineationHom g.val, g.val, g.property, rfl⟩ = QuotientGroup.mk g := by
  apply G.quotientScalarSubgroupMulEquivCollineationSubgroup.injective
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- Over a field $K$, the cardinality of $G \le \mathrm{GL}_K(V)$ equals
$|G_{\mathrm{coll}}| \cdot |G_{\mathrm{scal}}|$. -/
theorem Subgroup.natCard_eq_natCard_collineationSubgroup_mul_scalarSubgroup
    (G : Subgroup (V ≃ₗ[K] V)) :
    Nat.card G = Nat.card G.collineationSubgroup * Nat.card G.scalarSubgroup := by
  rw [← Nat.card_congr G.quotientScalarSubgroupMulEquivCollineationSubgroup.toEquiv,
    Subgroup.card_eq_card_quotient_mul_card_subgroup G.scalarSubgroup]

/-- If $z \in \mathrm{GL}_K(V)$ commutes with every $g \in G$, then every eigenspace of $z$ is
$G$-invariant. -/
theorem Subgroup.eigenspace_isInvariant_of_commute {G : Subgroup (V ≃ₗ[K] V)} {z : V ≃ₗ[K] V}
    (hcomm : ∀ g ∈ G, g * z = z * g) (μ : K) :
    (Module.End.eigenspace z.toLinearMap μ).IsInvariant G := by
  intro g hg v hv
  rw [Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap] at hv ⊢
  rw [← mul_apply_eq_comp, ← hcomm g hg, mul_apply_eq_comp, hv, map_smul]

/-- If $G \le \mathrm{GL}_K(V)$ is an irreducible linear group and $z \in \mathrm{GL}_K(V)$
commutes with every $g \in G$ and admits an eigenvalue $\mu \in K$, then $\mu$ arises from a unit
$c \in K^\times$ with $z = c \cdot \mathrm{id}_V$. -/
theorem Subgroup.eq_toModuleAut_of_isIrreducibleLinearGroup_of_hasEigenvalue
    {G : Subgroup (V ≃ₗ[K] V)} (hG : G.IsIrreducibleLinearGroup) {z : V ≃ₗ[K] V}
    (hcomm : ∀ g ∈ G, g * z = z * g) {μ : K} (hμ : Module.End.HasEigenvalue z.toLinearMap μ) :
    ∃ c : Kˣ, (c : K) = μ ∧ z = DistribMulAction.toModuleAut K V c := by
  have htop : Module.End.eigenspace z.toLinearMap μ = ⊤ :=
    (hG.2 _ (Subgroup.eigenspace_isInvariant_of_commute hcomm μ)).resolve_left
      (Module.End.hasEigenvalue_iff.mp hμ)
  have hz_apply : ∀ v : V, z v = μ • v := fun v ↦ by
    have hmem : v ∈ Module.End.eigenspace z.toLinearMap μ := htop ▸ Submodule.mem_top
    rwa [Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap] at hmem
  have : Nontrivial V := hG.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    have hzv := hz_apply v
    rw [zero_smul] at hzv
    exact hv (z.injective (hzv.trans (map_zero z).symm))
  exact ⟨Units.mk0 μ hμ0, rfl, LinearEquiv.ext fun x ↦ by
    simp [hz_apply x, Units.smul_def]⟩

/-- **Schur's lemma for irreducible linear groups**: for an irreducible linear group
$G \le \mathrm{GL}_K(V)$ on a finite-dimensional vector space $V$ over an algebraically closed
field $K$, the scalar subgroup $G_{\mathrm{scal}}$ equals the center $Z(G)$. -/
theorem Subgroup.scalarSubgroup_eq_center_of_isIrreducibleLinearGroup
    [IsAlgClosed K] [FiniteDimensional K V]
    {G : Subgroup (V ≃ₗ[K] V)} (hG : G.IsIrreducibleLinearGroup) :
    G.scalarSubgroup = Subgroup.center G := by
  apply le_antisymm (Subgroup.scalarSubgroup_le_center G)
  intro z hz
  rw [Subgroup.mem_center_iff] at hz
  have : Nontrivial V := hG.1
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (z : V ≃ₗ[K] V).toLinearMap
  have hcomm : ∀ g ∈ G, g * (z : V ≃ₗ[K] V) = (z : V ≃ₗ[K] V) * g := fun g hg ↦
    congrArg Subtype.val (hz ⟨g, hg⟩)
  obtain ⟨c, -, hc⟩ :=
    Subgroup.eq_toModuleAut_of_isIrreducibleLinearGroup_of_hasEigenvalue hG hcomm hμ
  exact Subgroup.mem_scalarSubgroup_iff.mpr ⟨c, hc.symm⟩

/-- Over a field $K$, when $G_{\mathrm{scal}} = Z(G)$, one has
$|G| = |G_{\mathrm{coll}}| \cdot |Z(G)|$. -/
theorem Subgroup.natCard_eq_natCard_collineationSubgroup_mul_center
    {G : Subgroup (V ≃ₗ[K] V)} (hZ : G.scalarSubgroup = Subgroup.center G) :
    Nat.card G = Nat.card G.collineationSubgroup * Nat.card (Subgroup.center G) := by
  rw [← hZ, Subgroup.natCard_eq_natCard_collineationSubgroup_mul_scalarSubgroup]

end Field

section PlaneWitnesses

/-- The coordinate-swap linear equivalence $S(x_0, x_1) = (x_1, x_0)$ on $\mathrm{Fin}\,2 \to R$
over a semiring $R$. -/
def LinearEquiv.coordSwapFinTwo (R : Type*) [Semiring R] : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
  LinearEquiv.funCongrLeft R R (Equiv.swap (0 : Fin 2) 1)

lemma LinearEquiv.coordSwapFinTwo_def (R : Type*) [Semiring R] :
    LinearEquiv.coordSwapFinTwo R = LinearEquiv.funCongrLeft R R (Equiv.swap (0 : Fin 2) 1) :=
  rfl

@[simp, grind =]
lemma LinearEquiv.coordSwapFinTwo_apply_zero {R : Type*} [Semiring R] (x : Fin 2 → R) :
    LinearEquiv.coordSwapFinTwo R x 0 = x 1 := by
  simp [LinearEquiv.coordSwapFinTwo]

@[simp, grind =]
lemma LinearEquiv.coordSwapFinTwo_apply_one {R : Type*} [Semiring R] (x : Fin 2 → R) :
    LinearEquiv.coordSwapFinTwo R x 1 = x 0 := by
  simp [LinearEquiv.coordSwapFinTwo]

/-- The second-coordinate sign reflection $\Omega(x_0, x_1) = (x_0, -x_1)$ on
$\mathrm{Fin}\,2 \to R$ over a ring $R$. -/
def LinearEquiv.signReflectFinTwo (R : Type*) [Ring R] : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) where
  toFun x := ![x 0, -x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  invFun x := ![x 0, -x 1]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp

lemma LinearEquiv.signReflectFinTwo_def (R : Type*) [Ring R] (x : Fin 2 → R) :
    LinearEquiv.signReflectFinTwo R x = ![x 0, -x 1] :=
  rfl

@[simp, grind =]
lemma LinearEquiv.signReflectFinTwo_apply_zero {R : Type*} [Ring R] (x : Fin 2 → R) :
    LinearEquiv.signReflectFinTwo R x 0 = x 0 :=
  rfl

@[simp, grind =]
lemma LinearEquiv.signReflectFinTwo_apply_one {R : Type*} [Ring R] (x : Fin 2 → R) :
    LinearEquiv.signReflectFinTwo R x 1 = -x 1 :=
  rfl

/-- The dihedral reflection subgroup $D_4 = \langle S, \Omega \rangle \le \mathrm{GL}_2(R)$
generated by `LinearEquiv.coordSwapFinTwo R` and `LinearEquiv.signReflectFinTwo R`. -/
def Subgroup.dihedralFinTwo (R : Type*) [Ring R] :
    Subgroup ((Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) :=
  Subgroup.closure {LinearEquiv.coordSwapFinTwo R, LinearEquiv.signReflectFinTwo R}

lemma Subgroup.dihedralFinTwo_def (R : Type*) [Ring R] :
    Subgroup.dihedralFinTwo R =
      Subgroup.closure {LinearEquiv.coordSwapFinTwo R, LinearEquiv.signReflectFinTwo R} :=
  rfl

@[simp]
lemma Subgroup.coordSwapFinTwo_mem_dihedralFinTwo (R : Type*) [Ring R] :
    LinearEquiv.coordSwapFinTwo R ∈ Subgroup.dihedralFinTwo R :=
  Subgroup.subset_closure (by simp)

@[simp]
lemma Subgroup.signReflectFinTwo_mem_dihedralFinTwo (R : Type*) [Ring R] :
    LinearEquiv.signReflectFinTwo R ∈ Subgroup.dihedralFinTwo R :=
  Subgroup.subset_closure (by simp)

private lemma finTwo_ext {R : Type*} {x y : Fin 2 → R} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Non-vacuity witness: the dihedral reflection subgroup $D_4 = \langle S, \Omega \rangle$ is an
irreducible linear group on $\mathrm{Fin}\,2 \to \mathbb{C}$. -/
theorem Subgroup.isIrreducibleLinearGroup_dihedralFinTwo :
    (Subgroup.dihedralFinTwo ℂ).IsIrreducibleLinearGroup := by
  refine ⟨inferInstance, fun W hW ↦ ?_⟩
  rw [or_iff_not_imp_left]
  intro hne
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hex : ∃ w ∈ W, w 0 ≠ 0 := by
    by_cases hv_zero : v 0 ≠ 0
    · exact ⟨v, hvW, hv_zero⟩
    · push Not at hv_zero
      have hv_one : v 1 ≠ 0 := fun h1 ↦ hv0 (finTwo_ext hv_zero h1)
      refine ⟨LinearEquiv.coordSwapFinTwo ℂ v,
        hW _ (Subgroup.coordSwapFinTwo_mem_dihedralFinTwo ℂ) v hvW, ?_⟩
      simpa using hv_one
  obtain ⟨w, hwW, hw0⟩ := hex
  let e0 : Fin 2 → ℂ := ![1, 0]
  let e1 : Fin 2 → ℂ := ![0, 1]
  have he0 : e0 ∈ W := by
    have hsum : w + LinearEquiv.signReflectFinTwo ℂ w ∈ W :=
      W.add_mem hwW (hW _ (Subgroup.signReflectFinTwo_mem_dihedralFinTwo ℂ) w hwW)
    have hscale : (2 * w 0)⁻¹ • (w + LinearEquiv.signReflectFinTwo ℂ w) = e0 := by
      have h2w : 2 * w 0 ≠ 0 := mul_ne_zero two_ne_zero hw0
      apply finTwo_ext
      · simp only [Pi.smul_apply, Pi.add_apply, LinearEquiv.signReflectFinTwo_apply_zero,
          smul_eq_mul, e0, Matrix.cons_val_zero]
        rw [← two_mul, inv_mul_cancel₀ h2w]
      · simp [e0]
    exact hscale ▸ W.smul_mem (2 * w 0)⁻¹ hsum
  have he1 : e1 ∈ W := by
    have hs : LinearEquiv.coordSwapFinTwo ℂ e0 = e1 :=
      finTwo_ext (by simp [e0, e1]) (by simp [e0, e1])
    exact hs ▸ hW _ (Subgroup.coordSwapFinTwo_mem_dihedralFinTwo ℂ) e0 he0
  rw [eq_top_iff]
  intro u _
  have hu : u = u 0 • e0 + u 1 • e1 :=
    finTwo_ext (by simp [e0, e1]) (by simp [e0, e1])
  rw [hu]
  exact W.add_mem (W.smul_mem (u 0) he0) (W.smul_mem (u 1) he1)

/-- Non-vacuity witness: the full general linear group $\mathrm{GL}_2(\mathbb{C})$ is an
irreducible linear group on $\mathrm{Fin}\,2 \to \mathbb{C}$. -/
theorem Subgroup.isIrreducibleLinearGroup_top_finTwo :
    (⊤ : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))).IsIrreducibleLinearGroup :=
  Subgroup.isIrreducibleLinearGroup_dihedralFinTwo.mono le_top

/-- Over $\mathbb{C}$, the scalar subgroup of $D_4 = \langle S, \Omega \rangle$ equals its center
$Z(D_4)$. -/
theorem Subgroup.scalarSubgroup_dihedralFinTwo_eq_center :
    (Subgroup.dihedralFinTwo ℂ).scalarSubgroup = Subgroup.center (Subgroup.dihedralFinTwo ℂ) :=
  Subgroup.scalarSubgroup_eq_center_of_isIrreducibleLinearGroup
    Subgroup.isIrreducibleLinearGroup_dihedralFinTwo

/-- Non-degeneracy witness: the cyclic reflection subgroup
$\langle \Omega \rangle \le \mathrm{GL}_2(\mathbb{C})$ generated by
$\Omega(x_0, x_1) = (x_0, -x_1)$ is nontrivial. -/
theorem Subgroup.closure_signReflectFinTwo_ne_bot :
    Subgroup.closure {LinearEquiv.signReflectFinTwo ℂ} ≠ ⊥ := by
  intro h
  have hmem : LinearEquiv.signReflectFinTwo ℂ ∈
      (⊥ : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))) :=
    h ▸ Subgroup.mem_closure_singleton_self _
  have h1 := congrFun (congrArg (fun f : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) ↦ f ![0, 1])
    (Subgroup.mem_bot.mp hmem)) 1
  norm_num [LinearEquiv.signReflectFinTwo_apply_one] at h1

/-- Non-vacuity witness for `Submodule.IsInvariant`: the proper nonzero coordinate line
$\mathbb{C} \cdot (1, 0)$ is invariant under the nontrivial reflection subgroup
$\langle \Omega \rangle \le \mathrm{GL}_2(\mathbb{C})$. -/
theorem Submodule.isInvariant_span_finTwo_closure_signReflectFinTwo :
    (ℂ ∙ (![1, 0] : Fin 2 → ℂ)).IsInvariant
      (Subgroup.closure {LinearEquiv.signReflectFinTwo ℂ}) := by
  have hfix : ∀ g ∈ Subgroup.closure {LinearEquiv.signReflectFinTwo ℂ},
      ∀ w ∈ (ℂ ∙ (![1, 0] : Fin 2 → ℂ)), g w = w := fun g hg ↦
    Subgroup.closure_induction
      (fun x hx w hw ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        exact finTwo_ext (by simp) (by simp))
      (fun _ _ ↦ rfl)
      (fun _ _ _ _ hx hy w hw ↦ by rw [mul_apply_eq_comp, hy w hw, hx w hw])
      (fun x _ hx w hw ↦ x.injective (by simpa using (hx w hw).symm))
      hg
  exact fun g hg w hw ↦ (hfix g hg w hw).symm ▸ hw

/-- The coordinate line $\mathbb{C} \cdot (1, 0)$ is invariant under the trivial subgroup
$\bot \le \mathrm{GL}_2(\mathbb{C})$. -/
theorem Submodule.isInvariant_span_finTwo_bot :
    (ℂ ∙ (![1, 0] : Fin 2 → ℂ)).IsInvariant
      (⊥ : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))) :=
  Submodule.isInvariant_span_finTwo_closure_signReflectFinTwo.anti bot_le

/-- Non-tautology witness for `Submodule.IsInvariant`: the coordinate line $\mathbb{C} \cdot (1, 0)$
is not invariant under $\mathrm{GL}_2(\mathbb{C})$. -/
theorem Submodule.not_isInvariant_span_finTwo_top :
    ¬ (ℂ ∙ (![1, 0] : Fin 2 → ℂ)).IsInvariant
      (⊤ : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))) := by
  intro h
  have hmem := h (LinearEquiv.coordSwapFinTwo ℂ) (Subgroup.mem_top _) (![1, 0] : Fin 2 → ℂ)
    (Submodule.mem_span_singleton_self _)
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have h1 := congrFun hc 1
  simp [LinearEquiv.coordSwapFinTwo_apply_one] at h1

/-- Non-tautology witness for `Subgroup.IsIrreducibleLinearGroup`: the nontrivial reflection
subgroup $\langle \Omega \rangle \le \mathrm{GL}_2(\mathbb{C})$ is not irreducible on
$\mathrm{Fin}\,2 \to \mathbb{C}$. -/
theorem Subgroup.not_isIrreducibleLinearGroup_closure_signReflectFinTwo :
    ¬ (Subgroup.closure {LinearEquiv.signReflectFinTwo ℂ}).IsIrreducibleLinearGroup := by
  intro ⟨_, h⟩
  rcases h _ Submodule.isInvariant_span_finTwo_closure_signReflectFinTwo with hbot | htop
  · have hmem : (![1, 0] : Fin 2 → ℂ) ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) :=
      hbot ▸ Submodule.mem_span_singleton_self _
    have h0 := congrFun ((Submodule.mem_bot ℂ).mp hmem) 0
    norm_num at h0
  · have hmem : (![0, 1] : Fin 2 → ℂ) ∈ (ℂ ∙ (![1, 0] : Fin 2 → ℂ)) :=
      htop.symm ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have h1 := congrFun hc 1
    norm_num at h1

/-- Non-tautology witness for `Subgroup.IsIrreducibleLinearGroup`: the trivial subgroup
$\bot \le \mathrm{GL}_2(\mathbb{C})$ is not irreducible on $\mathrm{Fin}\,2 \to \mathbb{C}$. -/
theorem Subgroup.not_isIrreducibleLinearGroup_bot_finTwo :
    ¬ (⊥ : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))).IsIrreducibleLinearGroup :=
  fun h ↦ Subgroup.not_isIrreducibleLinearGroup_closure_signReflectFinTwo (h.mono bot_le)

/-- Non-tautology witness for `LinearEquiv.ambientScalarSubgroup`: the coordinate-swap reflection
$S(x_0, x_1) = (x_1, x_0)$ is not a scalar automorphism on $\mathrm{Fin}\,2 \to \mathbb{C}$. -/
theorem LinearEquiv.coordSwapFinTwo_notMem_ambientScalarSubgroup :
    LinearEquiv.coordSwapFinTwo ℂ ∉ LinearEquiv.ambientScalarSubgroup ℂ (Fin 2 → ℂ) := by
  intro hmem
  rcases LinearEquiv.mem_ambientScalarSubgroup_iff.mp hmem with ⟨c, hc⟩
  have h1 := congrFun (congrArg (fun f : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) ↦ f ![1, 0]) hc) 1
  simp [LinearEquiv.coordSwapFinTwo_apply_one] at h1

end PlaneWitnesses
