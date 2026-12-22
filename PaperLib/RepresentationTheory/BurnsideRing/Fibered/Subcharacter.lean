module

public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType

/-!
# Subcharacters and Conjugation Orbits

This module defines subgroup homomorphism conjugation `RepresentationTheory.Subcharacter.conjHom`,
subcharacters (monomial pairs) $(H, \varphi)$ (`RepresentationTheory.Subcharacter`) with their
$G$-conjugation action, point stabilizers $N_G(H, \varphi)$, and graph subgroups
$\Gamma_\varphi(H) \le G \times A$, as well as the conjugation orbit quotient
$G \backslash \mathcal{M}_G^A$ (`RepresentationTheory.SubcharacterOrbit`) and conjugacy-invariant
cardinalities `RepresentationTheory.SubcharacterOrbit.stabilizerCard` and
`RepresentationTheory.SubcharacterOrbit.subgroupCard`.

## Main declarations

- `RepresentationTheory.Subcharacter.conjHom`: conjugation ${}^g\varphi : g H g^{-1} \to^* A$ of
  $\varphi : H \to^* A$.
- `RepresentationTheory.Subcharacter`, `RepresentationTheory.Subcharacter.stabilizer`,
  `RepresentationTheory.Subcharacter.graph`: monomial pairs $(H, \varphi)$, conjugation action,
  stabilizers $N_G(H, \varphi)$, and graph subgroups $\Gamma_\varphi(H)$.
- `RepresentationTheory.SubcharacterOrbit`, `RepresentationTheory.SubcharacterOrbit.mk`,
  `RepresentationTheory.SubcharacterOrbit.stabilizerCard`,
  `RepresentationTheory.SubcharacterOrbit.subgroupCard`: orbit quotient
  $G \backslash \mathcal{M}_G^A$ and invariants.

## References

* Benjamín García, Alberto G. Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and
  cyclic fiber groups*, arXiv:2406.14513 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

universe u v

namespace RepresentationTheory

/-! ### 1. Subcharacters and Conjugation of Subgroup Homomorphisms -/

/-- A monomial pair (or $A$-subcharacter) $(H, \varphi)$ of $G$ with $H \le G$ and
$\varphi : H \to^* A$. -/
structure Subcharacter (G : Type u) (A : Type v) [Group G] [Group A] where
  /-- The underlying subgroup $H \le G$. -/
  subgroup : Subgroup G
  /-- The character homomorphism $\varphi : H \to^* A$. -/
  hom : subgroup →* A

namespace Subcharacter

section ConjHom

variable {G : Type*} {A : Type*} [Group G] [Group A]

/-- Conjugation ${}^g\varphi : g H g^{-1} \to^* A$ mapping $x \mapsto \varphi(g^{-1} x g)$. -/
def conjHom {H : Subgroup G} (g : G) (φ : H →* A) : (MulAut.conj g • H : Subgroup G) →* A where
  toFun x := φ ⟨g⁻¹ * x.val * g, by
    simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp x.property⟩
  map_one' := (congrArg φ (Subtype.ext (by simp : g⁻¹ * (1 : G) * g = 1))).trans (map_one φ)
  map_mul' x y :=
    (congrArg φ (Subtype.ext (by simp only [Subgroup.coe_mul]; group))).trans (map_mul φ _ _)

/-- Unfolding lemma for `Subcharacter.conjHom`. -/
lemma conjHom_def {H : Subgroup G} (g : G) (φ : H →* A) :
    conjHom g φ =
      { toFun := fun x ↦ φ ⟨g⁻¹ * x.val * g, by
          simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp x.property⟩
        map_one' := (conjHom g φ).map_one'
        map_mul' := (conjHom g φ).map_mul' } := rfl

/-- Evaluating `Subcharacter.conjHom g φ` on $x \in g H g^{-1}$ gives $\varphi(g^{-1} x g)$. -/
@[simp, grind =]
lemma conjHom_apply {H : Subgroup G} (g : G) (φ : H →* A) (x : (MulAut.conj g • H : Subgroup G)) :
    conjHom g φ x = φ ⟨g⁻¹ * x.val * g, by
      simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp x.property⟩ := rfl

/-- Conjugating a subgroup homomorphism by $1 \in G$ recovers the original homomorphism. -/
lemma conjHom_one {H : Subgroup G} (φ : H →* A) :
    (conjHom (1 : G) φ).comp (Subgroup.inclusion (by simp)) = φ := by
  ext ⟨x, hx⟩; exact congrArg φ (Subtype.ext (by simp))

/-- Conjugation by $g_1 g_2$ agrees with iterated conjugation by $g_2$ then $g_1$. -/
lemma conjHom_mul {H : Subgroup G} (g₁ g₂ : G) (φ : H →* A) :
    (conjHom (g₁ * g₂) φ).comp (Subgroup.inclusion (by rw [map_mul, mul_smul])) =
      conjHom g₁ (conjHom g₂ φ) := by
  ext ⟨x, hx⟩; exact congrArg φ (Subtype.ext (by simp only [Subgroup.coe_inclusion]; group))

/-- Conjugation commutes with restriction along a subgroup inclusion $H \le K$. -/
lemma conjHom_comp_inclusion {H K : Subgroup G} (hHK : H ≤ K) (g : G) (φ : K →* A) :
    (conjHom g φ).comp
        (Subgroup.inclusion (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hHK)) =
      conjHom g (φ.comp (Subgroup.inclusion hHK)) := by
  ext ⟨x, hx⟩; exact congrArg φ (Subtype.ext rfl)

end ConjHom

section ConjHomComm

variable {G : Type*} {A : Type*} [Group G] [CommGroup A]

/-- Conjugation preserves pointwise products of homomorphisms into a commutative group $A$. -/
lemma conjHom_mul_hom {H : Subgroup G} (g : G) (φ ψ : H →* A) :
    conjHom g (φ * ψ) = conjHom g φ * conjHom g ψ := by ext ⟨x, hx⟩; simp

/-- When $A$ is abelian, conjugating $\varphi : H \to^* A$ by $h \in H$ acts trivially. -/
lemma conjHom_triv {H : Subgroup G} {h : G} (hh : h ∈ H) (φ : H →* A) :
    (conjHom h φ).comp (Subgroup.inclusion (fun x hx ↦
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by
        simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hh) hx) hh) :
      H ≤ MulAut.conj h • H)) = φ := by
  ext ⟨x, hx⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, conjHom_apply]
  have hmem : (⟨h⁻¹ * x * h, by
      simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hh) hx) hh⟩ : H) =
      ⟨h, hh⟩⁻¹ * ⟨x, hx⟩ * ⟨h, hh⟩ := by ext; rfl
  rw [hmem, map_mul, map_mul, map_inv]
  exact inv_mul_cancel_comm _ _

/-- Elementwise form of `Subcharacter.conjHom_triv`. -/
lemma conjHom_triv_apply {H : Subgroup G} {h : G} (hh : h ∈ H) (φ : H →* A) (x : G)
    (hx : x ∈ (MulAut.conj h • H : Subgroup G)) (hx' : x ∈ H) :
    conjHom h φ ⟨x, hx⟩ = φ ⟨x, hx'⟩ := by
  simpa using DFunLike.congr_fun (conjHom_triv hh φ) ⟨x, hx'⟩

end ConjHomComm

/-! ### 2. Subcharacter Structure, Action, and Conjugation Orbits -/

section Basic

variable {G : Type u} {A : Type v} [Group G] [Group A]

/-- Extensionality for `Subcharacter`: equal subgroups and pointwise equal homomorphisms. -/
@[ext]
lemma ext {p q : Subcharacter G A} (hsub : p.subgroup = q.subgroup)
    (hhom : ∀ (x : G) (hp : x ∈ p.subgroup) (hq : x ∈ q.subgroup),
      p.hom ⟨x, hp⟩ = q.hom ⟨x, hq⟩) : p = q := by
  rcases p with ⟨H₁, φ₁⟩; rcases q with ⟨H₂, φ₂⟩
  dsimp only at hsub hhom; subst hsub; congr 1; ext ⟨x, hx⟩; exact hhom x hx hx

/-- Extensionality characterization for `Subcharacter`. -/
lemma eq_iff {p q : Subcharacter G A} :
    p = q ↔ p.subgroup = q.subgroup ∧
      ∀ (x : G) (hp : x ∈ p.subgroup) (hq : x ∈ q.subgroup), p.hom ⟨x, hp⟩ = q.hom ⟨x, hq⟩ :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ _ _ ↦ rfl⟩, fun ⟨h1, h2⟩ ↦ ext h1 h2⟩

/-- Left conjugation action of $G$ on `Subcharacter G A`: $g \cdot (H, \varphi) =
(g H g^{-1}, {}^g\varphi)$. -/
instance instMulAction : MulAction G (Subcharacter G A) where
  smul g p := ⟨MulAut.conj g • p.subgroup, conjHom g p.hom⟩
  one_smul p := by
    refine ext ?_ fun x _ _ ↦ congrArg p.hom (Subtype.ext (by simp))
    change MulAut.conj (1 : G) • p.subgroup = p.subgroup
    simp
  mul_smul g₁ g₂ p := by
    refine ext ?_ fun x _ _ ↦ congrArg p.hom (Subtype.ext (by group))
    change MulAut.conj (g₁ * g₂) • p.subgroup = MulAut.conj g₁ • (MulAut.conj g₂ • p.subgroup)
    rw [map_mul, mul_smul]

/-- Unfolding lemma for scalar multiplication on `Subcharacter G A`. -/
lemma smul_def (g : G) (p : Subcharacter G A) :
    g • p = ⟨MulAut.conj g • p.subgroup, conjHom g p.hom⟩ := rfl

/-- The subgroup of $g \cdot (H, \varphi)$ is $g H g^{-1}$. -/
@[simp, grind =]
lemma smul_subgroup (g : G) (p : Subcharacter G A) :
    (g • p).subgroup = MulAut.conj g • p.subgroup := rfl

/-- Evaluating $(g \cdot p).\mathrm{hom}$ at $x \in g H g^{-1}$ gives
$p.\mathrm{hom}(g^{-1} x g)$. -/
lemma smul_hom_apply (g : G) (p : Subcharacter G A)
    (x : (MulAut.conj g • p.subgroup : Subgroup G)) :
    (g • p).hom x = p.hom ⟨g⁻¹ * x.val * g, by
      have hx : x.val ∈ MulAut.conj g • p.subgroup := x.property
      simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx⟩ := rfl

/-- The stabilizer $N_G(H, \varphi) = \{g \in G \mid g \cdot (H, \varphi) = (H, \varphi)\}$. -/
def stabilizer (p : Subcharacter G A) : Subgroup G := MulAction.stabilizer G p

/-- Unfolding lemma for `Subcharacter.stabilizer`. -/
lemma stabilizer_def (p : Subcharacter G A) : p.stabilizer = MulAction.stabilizer G p := rfl

/-- Membership in `Subcharacter.stabilizer p` holds if and only if $g \cdot p = p$. -/
@[simp, grind =]
lemma mem_stabilizer_iff {p : Subcharacter G A} {g : G} : g ∈ p.stabilizer ↔ g • p = p := Iff.rfl

/-- Explicit subgroup-and-homomorphism characterization of membership in `p.stabilizer`. -/
lemma mem_stabilizer_iff' {p : Subcharacter G A} {g : G} :
    g ∈ p.stabilizer ↔ MulAut.conj g • p.subgroup = p.subgroup ∧
      ∀ (x : G) (hx : x ∈ p.subgroup) (hx' : g⁻¹ * x * g ∈ p.subgroup),
        p.hom ⟨g⁻¹ * x * g, hx'⟩ = p.hom ⟨x, hx⟩ := by
  rw [mem_stabilizer_iff, eq_iff]
  refine ⟨fun ⟨hsub, hhom⟩ ↦ ⟨hsub, fun x hx hx' ↦ ?_⟩, fun ⟨hsub, hhom⟩ ↦ ⟨hsub, fun x hp hq ↦ ?_⟩⟩
  · have h1 := hhom x (hsub.symm ▸ hx) hx
    rw [smul_hom_apply] at h1
    exact h1
  · have hx' : g⁻¹ * x * g ∈ p.subgroup := by
      have hp0 : x ∈ MulAut.conj g • p.subgroup := hp
      simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hp0
    rw [smul_hom_apply]
    exact hhom x hq hx'

/-- Every element stabilizing $(H, \varphi)$ normalizes $H$: $N_G(H, \varphi) \le N_G(H)$. -/
lemma stabilizer_le_normalizer (p : Subcharacter G A) :
    p.stabilizer ≤ Subgroup.normalizer (p.subgroup : Set G) := fun _ hg ↦
  Subgroup.conjAct_pointwise_smul_iff.mp ((mem_stabilizer_iff'.mp hg).1)

/-- The subgroup $H$ is normal inside the subcharacter stabilizer $N_G(H, \varphi)$. -/
instance instNormalSubgroupOfStabilizer (p : Subcharacter G A) :
    (p.subgroup.subgroupOf p.stabilizer).Normal where
  conj_mem n hn g := by
    have hconj : MulAut.conj g.val • p.subgroup = p.subgroup :=
        (mem_stabilizer_iff'.mp g.property).1
    have hmem : g.val * n.val * g.val⁻¹ ∈ MulAut.conj g.val • p.subgroup :=
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr
        (by simpa [mul_assoc] using Subgroup.mem_subgroupOf.mp hn)
    simpa [Subgroup.mem_subgroupOf, hconj] using hmem

/-- The graph subgroup $\Gamma_\varphi(H) = \{(h, \varphi(h)) \mid h \in H\} \le G \times A$. -/
def graph (p : Subcharacter G A) : Subgroup (G × A) where
  carrier := {x : G × A | ∃ hx : x.1 ∈ p.subgroup, x.2 = p.hom ⟨x.1, hx⟩}
  one_mem' := ⟨p.subgroup.one_mem, (map_one p.hom).symm⟩
  mul_mem' {x y} hx hy := ⟨p.subgroup.mul_mem hx.1 hy.1,
    by rw [Prod.snd_mul, hx.2, hy.2, ← map_mul]; rfl⟩
  inv_mem' {x} hx := ⟨p.subgroup.inv_mem hx.1, by rw [Prod.snd_inv, hx.2, ← map_inv]; rfl⟩

/-- Unfolding lemma for `Subcharacter.graph`. -/
lemma graph_def (p : Subcharacter G A) :
    p.graph = { carrier := {x : G × A | ∃ hx : x.1 ∈ p.subgroup, x.2 = p.hom ⟨x.1, hx⟩}
                one_mem' := ⟨p.subgroup.one_mem, (map_one p.hom).symm⟩
                mul_mem' := p.graph.mul_mem', inv_mem' := p.graph.inv_mem' } := rfl

/-- An element $(g, a) \in G \times A$ lies in $\Gamma_\varphi(H)$ iff $g \in H$ and
$a = \varphi(g)$. -/
@[simp, grind =]
lemma mem_graph_iff (p : Subcharacter G A) (x : G × A) :
    x ∈ p.graph ↔ ∃ hx : x.1 ∈ p.subgroup, x.2 = p.hom ⟨x.1, hx⟩ := Iff.rfl

/-- Conjugating $\Gamma_\varphi(H)$ by $(g, 1) \in G \times A$ gives
$\Gamma_{{}^g\varphi}(g H g^{-1})$.
-/
lemma conj_one_smul_graph (g : G) (p : Subcharacter G A) :
    MulAut.conj (g, (1 : A)) • p.graph = (g • p).graph := by
  ext ⟨x, a⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_graph_iff, mem_graph_iff]
  change (∃ hx : g⁻¹ * x * g ∈ p.subgroup, 1⁻¹ * a * 1 = p.hom ⟨g⁻¹ * x * g, hx⟩) ↔
    ∃ hx : x ∈ (g • p).subgroup, a = (g • p).hom ⟨x, hx⟩
  simp only [inv_one, one_mul, mul_one]
  refine ⟨fun ⟨hx, ha⟩ ↦ ?_, fun ⟨hx, ha⟩ ↦ ?_⟩
  · have hmem : x ∈ (g • p).subgroup := by
      rw [smul_subgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simpa [mul_assoc] using hx
    exact ⟨hmem, by rw [smul_hom_apply]; exact ha⟩
  · have hx0 : x ∈ MulAut.conj g • p.subgroup := hx
    have hx' : g⁻¹ * x * g ∈ p.subgroup := by
      simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx0
    exact ⟨hx', by rw [smul_hom_apply] at ha; exact ha⟩

/-- Two subcharacters have equal graph subgroups if and only if they are equal. -/
@[simp, grind =]
lemma graph_eq_iff {p q : Subcharacter G A} : p.graph = q.graph ↔ p = q := by
  refine ⟨fun h ↦ ext (le_antisymm ?_ ?_) fun x hp hq ↦ ?_, fun h ↦ h ▸ rfl⟩
  · intro x hx
    exact ((mem_graph_iff q (x, p.hom ⟨x, hx⟩)).mp (h ▸ (mem_graph_iff p _).mpr ⟨hx, rfl⟩)).1
  · intro x hx
    exact ((mem_graph_iff p (x, q.hom ⟨x, hx⟩)).mp (h.symm ▸ (mem_graph_iff q _).mpr ⟨hx, rfl⟩)).1
  · exact ((mem_graph_iff q (x, p.hom ⟨x, hp⟩)).mp (h ▸ (mem_graph_iff p _).mpr ⟨hp, rfl⟩)).2

/-- When $G$ is finite and $\mathrm{Hom}(H, A)$ is finite for every $H \le G$, `Subcharacter G A`
is finite. -/
theorem finite_of_finite_hom [Finite G] (hfin : ∀ H : Subgroup G, Finite (H →* A)) :
    Finite (Subcharacter G A) := by
  let _ : ∀ H : Subgroup G, Finite (H →* A) := hfin
  refine Finite.of_injective
    (fun p : Subcharacter G A ↦ (⟨p.subgroup, p.hom⟩ : Σ H : Subgroup G, H →* A))
    fun p q h ↦ ?_
  rcases p with ⟨H₁, φ₁⟩; rcases q with ⟨H₂, φ₂⟩; cases h; rfl

/-- When $G$ and $A$ are finite, `Subcharacter G A` is finite. -/
instance instFinite [Finite G] [Finite A] : Finite (Subcharacter G A) :=
  finite_of_finite_hom fun H ↦ Finite.of_injective (fun f : H →* A ↦ (f : H → A))
    DFunLike.coe_injective

end Basic

section SetoidDef

variable (G : Type u) (A : Type v) [Group G] [Group A]

/-- The $G$-conjugation equivalence setoid on `Subcharacter G A`. -/
def subcharacterSetoid : Setoid (Subcharacter G A) := MulAction.orbitRel G (Subcharacter G A)

/-- Unfolding lemma for `Subcharacter.subcharacterSetoid`. -/
lemma subcharacterSetoid_def :
    subcharacterSetoid G A = MulAction.orbitRel G (Subcharacter G A) := rfl

end SetoidDef

section Comm

variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- When $A$ is abelian, every element of $H$ stabilizes $(H, \varphi)$: $H \le N_G(H, \varphi)$.
-/
lemma subgroup_le_stabilizer (p : Subcharacter G A) : p.subgroup ≤ p.stabilizer := by
  intro h hh
  refine mem_stabilizer_iff'.mpr ⟨?_, fun x hx hx' ↦ ?_⟩
  · ext y; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hy_eq : y = h * (h⁻¹ * y * h) * h⁻¹ := by group
      rw [hy_eq]; exact p.subgroup.mul_mem (p.subgroup.mul_mem hh (by simpa [mul_assoc] using hy))
        (p.subgroup.inv_mem hh)
    · simpa [mul_assoc] using p.subgroup.mul_mem (p.subgroup.mul_mem (p.subgroup.inv_mem hh) hy) hh
  · have hmem : x ∈ MulAut.conj h • p.subgroup :=
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by
        simpa [mul_assoc] using
          p.subgroup.mul_mem (p.subgroup.mul_mem (p.subgroup.inv_mem hh) hx) hh)
    exact conjHom_triv_apply hh p.hom x hmem hx

/-- When $A$ is abelian, conjugating $\Gamma_\varphi(H)$ by $(g, a)$ equals
$\Gamma_{{}^g\varphi}(g H g^{-1})$. -/
lemma conj_smul_graph (g : G) (a : A) (p : Subcharacter G A) :
    MulAut.conj (g, a) • p.graph = (g • p).graph := by
  have heq : (g, a) = (g, (1 : A)) * (1, a) := by simp
  have h1a : MulAut.conj ((1 : G), a) • p.graph = p.graph := by
    ext ⟨x, b⟩; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_graph_iff, mem_graph_iff]
    change (∃ hx : (1 : G)⁻¹ * x * 1 ∈ p.subgroup,
        a⁻¹ * b * a = p.hom ⟨(1 : G)⁻¹ * x * 1, hx⟩) ↔
      ∃ hx : x ∈ p.subgroup, b = p.hom ⟨x, hx⟩
    simp [inv_mul_cancel_comm]
  rw [heq, map_mul, mul_smul, h1a, conj_one_smul_graph]

/-- When $A$ is abelian, $\Gamma_\varphi(H)$ and $\Gamma_\psi(K)$ are conjugate in $G \times A$
iff $(H, \varphi)$ and $(K, \psi)$ lie in the same $G$-orbit. -/
lemma isConjugate_graph_iff {p q : Subcharacter G A} :
    Subgroup.IsConjugate p.graph q.graph ↔ ∃ g : G, g • p = q := by
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ⟨(g, 1), hg ▸ conj_one_smul_graph g p⟩⟩
  rintro ⟨⟨g, a⟩, h⟩; rw [conj_smul_graph, graph_eq_iff] at h; exact ⟨g, h⟩

end Comm

end Subcharacter

/-- The type $G \backslash \mathcal{M}_G^A$ of $G$-conjugacy orbits of $A$-subcharacters of $G$.
-/
def SubcharacterOrbit (G : Type u) (A : Type v) [Group G] [Group A] : Type _ :=
  Quotient (Subcharacter.subcharacterSetoid G A)

namespace SubcharacterOrbit

section Basic

variable {G : Type u} {A : Type v} [Group G] [Group A]

/-- Quotient projection sending $(H, \varphi)$ to its orbit $[H, \varphi]_G$. -/
def mk (p : Subcharacter G A) : SubcharacterOrbit G A :=
  Quotient.mk (Subcharacter.subcharacterSetoid G A) p

/-- Unfolding lemma for `SubcharacterOrbit.mk`. -/
lemma mk_def (p : Subcharacter G A) :
    mk p = Quotient.mk (Subcharacter.subcharacterSetoid G A) p := rfl

/-- Quotient induction principle for `SubcharacterOrbit G A`. -/
@[elab_as_elim]
lemma ind {motive : SubcharacterOrbit G A → Prop}
    (h : ∀ p : Subcharacter G A, motive (mk p)) (o : SubcharacterOrbit G A) : motive o :=
  Quotient.ind h o

/-- Two subcharacters represent the same orbit iff some $g \in G$ conjugates one to the other. -/
@[simp, grind =]
lemma mk_eq_mk_iff {p q : Subcharacter G A} : mk p = mk q ↔ ∃ g : G, g • p = q := by
  change Quotient.mk (Subcharacter.subcharacterSetoid G A) p =
      Quotient.mk (Subcharacter.subcharacterSetoid G A) q ↔ _
  rw [Quotient.eq, Subcharacter.subcharacterSetoid_def]
  exact MulAction.orbitRel_apply.trans
    ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg]; exact inv_smul_smul g q⟩,
     fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg]; exact inv_smul_smul g p⟩⟩

/-- The orbit of the chosen representative `o.out` equals `o`. -/
@[simp] lemma mk_out (o : SubcharacterOrbit G A) : mk o.out = o := Quotient.out_eq o

/-- Conjugating a subcharacter by $g \in G$ preserves its orbit class. -/
@[simp, grind =]
lemma conj_smul_mk (g : G) (p : Subcharacter G A) : mk (g • p) = mk p :=
  mk_eq_mk_iff.mpr ⟨g⁻¹, inv_smul_smul g p⟩

/-- Conjugacy-invariant stabilizer order $\lvert N_G(H, \varphi) \rvert$ of $[H, \varphi]_G$. -/
noncomputable def stabilizerCard (o : SubcharacterOrbit G A) : ℕ :=
  Quotient.lift (s := Subcharacter.subcharacterSetoid G A)
    (fun p : Subcharacter G A ↦ Nat.card p.stabilizer)
    (fun _ q h ↦ by
      rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
      exact (Subgroup.IsConjugate.card_eq ⟨g, (MulAction.stabilizer_smul_eq g q).symm⟩).symm) o

/-- Unfolding lemma for `SubcharacterOrbit.stabilizerCard`. -/
lemma stabilizerCard_def (o : SubcharacterOrbit G A) :
    o.stabilizerCard = Quotient.lift (s := Subcharacter.subcharacterSetoid G A)
      (fun p : Subcharacter G A ↦ Nat.card p.stabilizer)
      (fun _ q h ↦ by
        rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
        exact (Subgroup.IsConjugate.card_eq ⟨g, (MulAction.stabilizer_smul_eq g q).symm⟩).symm)
      o := rfl

/-- Evaluating `SubcharacterOrbit.stabilizerCard` at `[p]_G` gives `Nat.card p.stabilizer`. -/
@[simp, grind =]
lemma stabilizerCard_mk (p : Subcharacter G A) :
    (mk p).stabilizerCard = Nat.card p.stabilizer := rfl

/-- In a finite group $G$, every subcharacter orbit has positive stabilizer cardinality. -/
lemma stabilizerCard_pos [Finite G] (o : SubcharacterOrbit G A) : 0 < o.stabilizerCard :=
  ind (fun _ ↦ Nat.card_pos) o

/-- Conjugacy-invariant subgroup order $\lvert H \rvert$ of $[H, \varphi]_G$. -/
noncomputable def subgroupCard (o : SubcharacterOrbit G A) : ℕ :=
  Quotient.lift (s := Subcharacter.subcharacterSetoid G A)
    (fun p : Subcharacter G A ↦ Nat.card p.subgroup)
    (fun _ q h ↦ by
      rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
      exact (Subgroup.IsConjugate.card_eq ⟨g, (Subcharacter.smul_subgroup g q).symm⟩).symm) o

/-- Unfolding lemma for `SubcharacterOrbit.subgroupCard`. -/
lemma subgroupCard_def (o : SubcharacterOrbit G A) :
    o.subgroupCard = Quotient.lift (s := Subcharacter.subcharacterSetoid G A)
      (fun p : Subcharacter G A ↦ Nat.card p.subgroup)
      (fun _ q h ↦ by
        rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
        exact (Subgroup.IsConjugate.card_eq ⟨g, (Subcharacter.smul_subgroup g q).symm⟩).symm)
      o := rfl

/-- Evaluating `SubcharacterOrbit.subgroupCard` at `[p]_G` gives `Nat.card p.subgroup`. -/
@[simp, grind =]
lemma subgroupCard_mk (p : Subcharacter G A) : (mk p).subgroupCard = Nat.card p.subgroup := rfl

/-- In a finite group $G$, every subcharacter orbit has positive subgroup cardinality. -/
lemma subgroupCard_pos [Finite G] (o : SubcharacterOrbit G A) : 0 < o.subgroupCard :=
  ind (fun _ ↦ Nat.card_pos) o

/-- When $G$ is finite and $\mathrm{Hom}(H, A)$ is finite for every $H \le G$,
`SubcharacterOrbit G A` is finite. -/
theorem finite_of_finite_hom [Finite G] (hfin : ∀ H : Subgroup G, Finite (H →* A)) :
    Finite (SubcharacterOrbit G A) :=
  have := Subcharacter.finite_of_finite_hom hfin
  Finite.of_surjective mk Quotient.mk_surjective

/-- When $G$ and $A$ are finite, `SubcharacterOrbit G A` is finite. -/
instance instFinite [Finite G] [Finite A] : Finite (SubcharacterOrbit G A) :=
  finite_of_finite_hom fun H ↦ Finite.of_injective (fun f : H →* A ↦ (f : H → A))
    DFunLike.coe_injective

end Basic

section Comm

variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- When $A$ is abelian, $[p]_G = [q]_G$ iff $\Gamma(p)$ and $\Gamma(q)$ are conjugate in
$G \times A$. -/
lemma mk_eq_mk_iff_isConjugate_graph {p q : Subcharacter G A} :
    mk p = mk q ↔ Subgroup.IsConjugate p.graph q.graph :=
  mk_eq_mk_iff.trans Subcharacter.isConjugate_graph_iff.symm

/-- When $A$ is abelian, `o.subgroupCard` divides `o.stabilizerCard`. -/
lemma subgroupCard_dvd_stabilizerCard (o : SubcharacterOrbit G A) :
    o.subgroupCard ∣ o.stabilizerCard :=
  ind (fun p ↦ Subgroup.card_dvd_of_le (Subcharacter.subgroup_le_stabilizer p)) o

end Comm

end SubcharacterOrbit

end RepresentationTheory
