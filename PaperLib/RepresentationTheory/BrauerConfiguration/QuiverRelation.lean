module

public import PaperLib.Combinatorics.Quiver.Subpath
public import PaperLib.RepresentationTheory.BrauerConfiguration.Defs
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# The Pruned Brauer Quiver, Relations, and Admissibility
This module constructs the pruned Brauer quiver $Q_\Gamma$, operator-order orbit paths $C(h, m)$,
special cycles $C_h$, Type 1/2/3 generating relations, the two-sided Brauer ideal $I_\Gamma$, and
the pruned Brauer configuration algebra $\Lambda_\Gamma(k) = k Q_\Gamma / I_\Gamma$ on
`TauCeti.pathAlgebra` and `TauCeti.Quiver.TotalPath`. We prove the path trichotomy, uniqueness of
positive-length orbit paths, admissibility $\mathfrak{R}^{N_\Gamma} \subseteq I_\Gamma \subseteq
\mathfrak{R}^2$ (`TauCeti.IsAdmissibleIdeal`), module-finiteness of $\Lambda_\Gamma(k)$, and over
any field $K$ that $\Lambda_\Gamma(K)$ is finite-dimensional and basic (`TauCeti.IsBasic`) with
$J(\Lambda_\Gamma(K)) = \pi_\Gamma(\mathfrak{R})$ and
$\Lambda_\Gamma(K) / J(\Lambda_\Gamma(K)) \simeq (\Gamma.\mathrm{Polygon} \to K)$.

## Main declarations
- `BrauerConfiguration.QuiverVertex`, `BrauerConfiguration.Arrow`, `BrauerConfiguration.instQuiver`,
  `BrauerConfiguration.arrowOfAngle`, `BrauerConfiguration.orbitPath`,
  `BrauerConfiguration.orbitTotalPath`, `BrauerConfiguration.specialCycleElem`: pruned quiver
  $Q_\Gamma$, operator-order orbit paths $C(h, m)$, and special cycles $C_h$.
- `BrauerConfiguration.type1RelElem`, `BrauerConfiguration.type2RelElem`,
  `BrauerConfiguration.type3RelElem`, `BrauerConfiguration.brauerRelationSet`,
  `BrauerConfiguration.brauerIdeal`, `BrauerConfiguration.BrauerAlgebra`,
  `BrauerConfiguration.admissibilityBound`: Type 1/2/3 relations, $I_\Gamma$, $\Lambda_\Gamma(k)$,
  and $N_\Gamma$.
- `BrauerConfiguration.HasType3Factor`, `BrauerConfiguration.orbitTotalPath_or_hasType3Factor`,
  `BrauerConfiguration.orbitTotalPath_inj_of_pos`,
  `BrauerConfiguration.isAdmissibleIdeal_brauerIdeal`, `BrauerConfiguration.isBasic_brauerAlgebra`,
  `BrauerConfiguration.quotientJacobsonBrauerAlgEquiv`: path trichotomy, orbit-path uniqueness,
  admissibility, and semisimple radical quotient.
-/

@[expose] public section
namespace BrauerConfiguration
open TauCeti TauCeti.PathAlgebra TauCeti.Quiver

section PrunedBrauerQuiver
variable {H : Type*}

/-- Vertex type $Q_0 \simeq \Gamma_1 = H / \psi$ of the pruned Brauer quiver $Q_\Gamma$. -/
@[ext] structure QuiverVertex (Γ : BrauerConfiguration H) where
  /-- The underlying polygon in $\Gamma_1 = H / \psi$. -/
  polygon : Γ.Polygon

namespace QuiverVertex
/-- Canonical equivalence between `BrauerConfiguration.QuiverVertex` and `Γ.Polygon`. -/
def equivPolygon (Γ : BrauerConfiguration H) : Γ.QuiverVertex ≃ Γ.Polygon :=
  ⟨QuiverVertex.polygon, QuiverVertex.mk, fun u ↦ by cases u; rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `QuiverVertex.equivPolygon` extracts the underlying polygon. -/
@[simp, grind =] lemma equivPolygon_apply (Γ : BrauerConfiguration H) (u : Γ.QuiverVertex) :
    equivPolygon Γ u = u.polygon := rfl

/-- Inverse evaluation of `QuiverVertex.equivPolygon` wraps a polygon via `QuiverVertex.mk`. -/
@[simp, grind =] lemma equivPolygon_symm_apply (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    (equivPolygon Γ).symm U = QuiverVertex.mk U := rfl

/-- The vertex type of $Q_\Gamma$ is always non-empty. -/
instance instNonempty (Γ : BrauerConfiguration H) : Nonempty Γ.QuiverVertex :=
  let ⟨U⟩ := Γ.polygon_nonempty; ⟨⟨U⟩⟩

/-- Finite vertex instance on `BrauerConfiguration.QuiverVertex` when $H$ is finite. -/
instance instFinite [Finite H] (Γ : BrauerConfiguration H) : Finite Γ.QuiverVertex :=
  Finite.of_equiv Γ.Polygon (equivPolygon Γ).symm

/-- `Fintype` instance on `BrauerConfiguration.QuiverVertex` when $\psi$ is decidable. -/
instance instFintype [Fintype H] (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] :
    Fintype Γ.QuiverVertex := Fintype.ofEquiv Γ.Polygon (equivPolygon Γ).symm

/-- Decidable equality on `BrauerConfiguration.QuiverVertex` when $\psi$ is decidable. -/
instance instDecidableEq (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] :
    DecidableEq Γ.QuiverVertex :=
  fun u v ↦ decidable_of_iff (u.polygon = v.polygon) QuiverVertex.ext_iff.symm
end QuiverVertex

/-- Canonical quiver-vertex projection $h \mapsto [h]$ in $Q_\Gamma$. -/
def qVertex (Γ : BrauerConfiguration H) (h : H) : Γ.QuiverVertex := ⟨Γ.polygonOf h⟩

/-- Definitional unfolding of `BrauerConfiguration.qVertex`. -/
lemma qVertex_def (Γ : BrauerConfiguration H) (h : H) : Γ.qVertex h = ⟨Γ.polygonOf h⟩ := rfl

/-- The underlying polygon of `Γ.qVertex h` is `Γ.polygonOf h`. -/
@[simp, grind =] lemma qVertex_polygon (Γ : BrauerConfiguration H) (h : H) :
    (Γ.qVertex h).polygon = Γ.polygonOf h := rfl

/-- Two angles determine the same vertex in $Q_\Gamma$ iff they are $\psi$-equivalent. -/
@[simp, grind =] lemma qVertex_eq_iff (Γ : BrauerConfiguration H) {h₁ h₂ : H} :
    Γ.qVertex h₁ = Γ.qVertex h₂ ↔ Γ.ψ h₁ h₂ := by
  rw [QuiverVertex.ext_iff, qVertex_polygon, qVertex_polygon, Γ.polygonOf_eq_iff]

/-- Two angles determine the same vertex in $Q_\Gamma$ iff they lie in the same polygon. -/
lemma qVertex_eq_iff_polygonOf_eq (Γ : BrauerConfiguration H) {h₁ h₂ : H} :
    Γ.qVertex h₁ = Γ.qVertex h₂ ↔ Γ.polygonOf h₁ = Γ.polygonOf h₂ := QuiverVertex.ext_iff

/-- The quiver-vertex projection `BrauerConfiguration.qVertex` is surjective. -/
lemma qVertex_surjective (Γ : BrauerConfiguration H) : Function.Surjective Γ.qVertex :=
  fun ⟨U⟩ ↦ let ⟨h, hh⟩ := Γ.polygonOf_surjective U; ⟨h, QuiverVertex.ext hh⟩

/-- Applying $\sigma$ preserves non-truncation of the incident vertex. -/
lemma not_isTruncated_σ (Γ : BrauerConfiguration H) {h : H} (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    ¬ Γ.IsTruncated (Γ.s (Γ.σ h)) := by rwa [Γ.s_σ]

/-- Iterating $\sigma$ preserves non-truncation of the incident vertex. -/
theorem not_isTruncated_σ_pow (Γ : BrauerConfiguration H) {h : H}
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (j : ℕ) : ¬ Γ.IsTruncated (Γ.s ((Γ.σ ^ j) h)) := by
  rwa [Γ.s_σ_pow]

/-- Directed arrows $\alpha_h : u \to v$ of $Q_\Gamma$ indexed by non-truncated angles $h \in H$. -/
@[ext] structure Arrow (Γ : BrauerConfiguration H) (u v : Γ.QuiverVertex) where
  /-- The underlying half-edge (angle) $h \in H$ indexing $\alpha_h$. -/
  angle : H
  /-- Non-truncation of the incident vertex $s(h)$. -/
  not_isTruncated : ¬ Γ.IsTruncated (Γ.s angle)
  /-- Source polygon $[h] = u$. -/
  source_eq : Γ.qVertex angle = u
  /-- Target polygon $[\sigma(h)] = v$. -/
  target_eq : Γ.qVertex (Γ.σ angle) = v

namespace Arrow
/-- Finite arrow-type instance on `BrauerConfiguration.Arrow` when $H$ is finite. -/
instance instFinite [Finite H] (Γ : BrauerConfiguration H) (u v : Γ.QuiverVertex) :
    Finite (Γ.Arrow u v) := Finite.of_injective (fun α : Γ.Arrow u v ↦ α.angle) fun _ _ ↦ Arrow.ext

/-- `Fintype` instance on `BrauerConfiguration.Arrow` when $H$ carries `Fintype`. -/
noncomputable instance instFintype [Fintype H] (Γ : BrauerConfiguration H)
    (u v : Γ.QuiverVertex) : Fintype (Γ.Arrow u v) := Fintype.ofFinite (Γ.Arrow u v)

/-- Decidable equality on `BrauerConfiguration.Arrow` when $H$ has decidable equality. -/
instance instDecidableEq [DecidableEq H] (Γ : BrauerConfiguration H) (u v : Γ.QuiverVertex) :
    DecidableEq (Γ.Arrow u v) :=
  fun α β ↦ decidable_of_iff (α.angle = β.angle) Arrow.ext_iff.symm
end Arrow

/-- `Quiver` structure on `BrauerConfiguration.QuiverVertex` defining $Q_\Gamma$. -/
instance instQuiver (Γ : BrauerConfiguration H) : Quiver Γ.QuiverVertex := ⟨Γ.Arrow⟩

/-- Finite hom-set instance on $Q_\Gamma$ when $H$ is finite. -/
instance instFiniteQuiverHom [Finite H] (Γ : BrauerConfiguration H) (u v : Γ.QuiverVertex) :
    Finite (u ⟶ v) := Arrow.instFinite Γ u v

/-- Canonical directed arrow $\alpha_h : [h] \to [\sigma(h)]$ in $Q_\Gamma$. -/
def arrowOfAngle (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.qVertex h ⟶ Γ.qVertex (Γ.σ h) := ⟨h, ht, rfl, rfl⟩

/-- Definitional unfolding of `BrauerConfiguration.arrowOfAngle`. -/
lemma arrowOfAngle_def (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.arrowOfAngle h ht = ⟨h, ht, rfl, rfl⟩ := rfl

/-- The underlying angle of `Γ.arrowOfAngle h ht` is $h$. -/
@[simp, grind =] lemma arrowOfAngle_angle (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : (Γ.arrowOfAngle h ht).angle = h := rfl

/-- Canonical bijection between bundled arrows of $Q_\Gamma$ and non-truncated angles of $H$. -/
def arrowTotalEquiv (Γ : BrauerConfiguration H) :
    Quiver.Total Γ.QuiverVertex ≃ {h : H // ¬ Γ.IsTruncated (Γ.s h)} :=
  ⟨fun τ ↦ ⟨τ.hom.angle, τ.hom.not_isTruncated⟩,
    fun h ↦ ⟨Γ.qVertex h.val, Γ.qVertex (Γ.σ h.val), Γ.arrowOfAngle h.val h.property⟩,
    by rintro ⟨u, v, ⟨h, ht, rfl, rfl⟩⟩; rfl, by rintro ⟨h, ht⟩; rfl⟩

/-- Coercing `Γ.arrowTotalEquiv τ` to $H$ extracts `τ.hom.angle`. -/
@[simp, grind =] lemma arrowTotalEquiv_apply_coe (Γ : BrauerConfiguration H)
    (τ : Quiver.Total Γ.QuiverVertex) : (Γ.arrowTotalEquiv τ : H) = τ.hom.angle := rfl

/-- Inverse evaluation of `BrauerConfiguration.arrowTotalEquiv`. -/
@[simp, grind =] lemma arrowTotalEquiv_symm_apply (Γ : BrauerConfiguration H)
    (h : {h : H // ¬ Γ.IsTruncated (Γ.s h)}) :
    Γ.arrowTotalEquiv.symm h =
        ⟨Γ.qVertex h.val, Γ.qVertex (Γ.σ h.val), Γ.arrowOfAngle h.val h.property⟩ := rfl

private lemma total_eq_iff_angle_eq (Γ : BrauerConfiguration H)
    {τ₁ τ₂ : Quiver.Total Γ.QuiverVertex} : τ₁ = τ₂ ↔ τ₁.hom.angle = τ₂.hom.angle := by
  rw [← Γ.arrowTotalEquiv.injective.eq_iff, Subtype.ext_iff, arrowTotalEquiv_apply_coe,
    arrowTotalEquiv_apply_coe]

private lemma ofHom_eq_ofHom_arrowOfAngle (Γ : BrauerConfiguration H) {u v : Γ.QuiverVertex}
    (e : u ⟶ v) : TotalPath.ofHom e = TotalPath.ofHom (Γ.arrowOfAngle e.angle e.not_isTruncated) :=
  by rcases e with ⟨h, ht, rfl, rfl⟩; rfl

/-- In a nondegenerate Brauer configuration, every polygon vertex $u \in Q_0$ has at least one
outgoing arrow in $Q_\Gamma$. -/
theorem exists_outArrow (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (u : Γ.QuiverVertex) :
    Nonempty (Σ v : Γ.QuiverVertex, u ⟶ v) :=
  let ⟨h, hh, ht⟩ := Γ.exists_not_isTruncated_of_isNondegenerate u.polygon
  ⟨⟨Γ.qVertex (Γ.σ h), ⟨h, ht, QuiverVertex.ext hh, rfl⟩⟩⟩
end PrunedBrauerQuiver

section OrbitPathsAndSpecialCycles
variable {H : Type*}

private lemma ofHom_arrowOfAngle_congr (Γ : BrauerConfiguration H) {h₁ h₂ : H} (heq : h₁ = h₂)
    (ht₁ : ¬ Γ.IsTruncated (Γ.s h₁)) (ht₂ : ¬ Γ.IsTruncated (Γ.s h₂)) :
    TotalPath.ofHom (Γ.arrowOfAngle h₁ ht₁) = TotalPath.ofHom (Γ.arrowOfAngle h₂ ht₂) := by
  subst heq; rfl

/-- The $m$-step directed orbit path $C(h, m)$ from $[h]$ to $[\sigma^m(h)]$ in $Q_\Gamma$. -/
def orbitPath (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    (m : ℕ) → Quiver.Path (Γ.qVertex h) (Γ.qVertex ((Γ.σ ^ m) h))
  | 0 => Quiver.Path.nil
  | m + 1 => (Γ.orbitPath h ht m).cons ⟨(Γ.σ ^ m) h, Γ.not_isTruncated_σ_pow ht m, rfl,
      congrArg Γ.qVertex (by rw [pow_succ', Equiv.Perm.mul_apply])⟩

/-- The $0$-step `BrauerConfiguration.orbitPath` is `Quiver.Path.nil`. -/
@[simp, grind =] lemma orbitPath_zero (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : Γ.orbitPath h ht 0 = Quiver.Path.nil := rfl

/-- The length of `Γ.orbitPath h ht m` equals $m$. -/
@[simp, grind =] lemma length_orbitPath (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : (m : ℕ) → (Γ.orbitPath h ht m).length = m
  | 0 => rfl
  | m + 1 => by simp [orbitPath, length_orbitPath Γ h ht m]

/-- The $m$-step orbit path $C(h, m)$ packaged in `TauCeti.Quiver.TotalPath Γ.QuiverVertex`. -/
def orbitTotalPath (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) :
    TotalPath Γ.QuiverVertex := ⟨Γ.qVertex h, Γ.qVertex ((Γ.σ ^ m) h), Γ.orbitPath h ht m⟩

/-- Definitional unfolding of `BrauerConfiguration.orbitTotalPath`. -/
lemma orbitTotalPath_def (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h))
    (m : ℕ) :
    Γ.orbitTotalPath h ht m = ⟨Γ.qVertex h, Γ.qVertex ((Γ.σ ^ m) h), Γ.orbitPath h ht m⟩ := rfl

/-- The source vertex of `Γ.orbitTotalPath h ht m` is `Γ.qVertex h`. -/
@[simp, grind =] lemma orbitTotalPath_fst (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) : (Γ.orbitTotalPath h ht m).1 = Γ.qVertex h := rfl

/-- The target vertex of `Γ.orbitTotalPath h ht m` is `Γ.qVertex ((Γ.σ ^ m) h)`. -/
@[simp, grind =] lemma orbitTotalPath_snd_fst (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) :
    (Γ.orbitTotalPath h ht m).2.1 = Γ.qVertex ((Γ.σ ^ m) h) := rfl

/-- The length of `Γ.orbitTotalPath h ht m` equals $m$. -/
@[simp, grind =] lemma length_orbitTotalPath (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) :
    (Γ.orbitTotalPath h ht m).2.2.length = m := Γ.length_orbitPath h ht m

private lemma orbitTotalPath_congr_angle (Γ : BrauerConfiguration H) {h₁ h₂ : H} (heq : h₁ = h₂)
    (ht₁ : ¬ Γ.IsTruncated (Γ.s h₁)) (ht₂ : ¬ Γ.IsTruncated (Γ.s h₂)) (m : ℕ) :
    Γ.orbitTotalPath h₁ ht₁ m = Γ.orbitTotalPath h₂ ht₂ m := by subst heq; rfl

/-- The $0$-step orbit path $C(h, 0)$ is the stationary path at $[h]$. -/
@[simp, grind =] theorem orbitTotalPath_zero (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : Γ.orbitTotalPath h ht 0 = TotalPath.nil (Γ.qVertex h) := by
  rw [TotalPath.nil_def]; rfl

/-- Recursive operator-order concatenation law $C(h, m + 1) = \alpha_{\sigma^m(h)} C(h, m)$ for
`TauCeti.Quiver.TotalPath.mul?`. -/
theorem orbitTotalPath_succ (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h))
    (m : ℕ) :
    (TotalPath.ofHom (Γ.arrowOfAngle ((Γ.σ ^ m) h) (Γ.not_isTruncated_σ_pow ht m))).mul?
      (Γ.orbitTotalPath h ht m) = some (Γ.orbitTotalPath h ht (m + 1)) := by
  let e : Γ.qVertex ((Γ.σ ^ m) h) ⟶ Γ.qVertex ((Γ.σ ^ (m + 1)) h) :=
    ⟨(Γ.σ ^ m) h, Γ.not_isTruncated_σ_pow ht m, rfl,
      congrArg Γ.qVertex (by rw [pow_succ', Equiv.Perm.mul_apply])⟩
  rw [← Γ.ofHom_eq_ofHom_arrowOfAngle e, TotalPath.ofHom_def, orbitTotalPath_def,
    orbitTotalPath_def, TotalPath.mul?_mk, Quiver.Path.comp_toPath_eq_cons]; rfl

/-- The $1$-step orbit path $C(h, 1)$ is the single-arrow path $\alpha_h$. -/
theorem orbitTotalPath_one (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.orbitTotalPath h ht 1 = TotalPath.ofHom (Γ.arrowOfAngle h ht) := by
  have hstep := Γ.orbitTotalPath_succ h ht 0
  have hnil := TotalPath.mul?_nil (TotalPath.ofHom (Γ.arrowOfAngle h ht))
  rw [TotalPath.ofHom_fst] at hnil
  rw [orbitTotalPath_zero, Γ.ofHom_arrowOfAngle_congr (by simp) (Γ.not_isTruncated_σ_pow ht 0) ht,
    hnil] at hstep
  exact (Option.some.inj hstep).symm

/-- Addition law $C(h, a + b) = C(\sigma^a(h), b)\, C(h, a)$ in operator multiplication order for
`TauCeti.Quiver.TotalPath.mul?`. -/
theorem orbitTotalPath_add (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h))
    (a b : ℕ) :
    (Γ.orbitTotalPath ((Γ.σ ^ a) h) (Γ.not_isTruncated_σ_pow ht a) b).mul?
      (Γ.orbitTotalPath h ht a) = some (Γ.orbitTotalPath h ht (a + b)) := by
  induction b with
  | zero =>
    rw [orbitTotalPath_zero, Nat.add_zero]; exact TotalPath.nil_mul? (Γ.orbitTotalPath h ht a)
  | succ b ih =>
    have hpow : (Γ.σ ^ b) ((Γ.σ ^ a) h) = (Γ.σ ^ (a + b)) h := by
      rw [add_comm a b, pow_add, Equiv.Perm.mul_apply]
    have hstep := Γ.orbitTotalPath_succ ((Γ.σ ^ a) h) (Γ.not_isTruncated_σ_pow ht a) b
    rw [Γ.ofHom_arrowOfAngle_congr hpow _ (Γ.not_isTruncated_σ_pow ht (a + b))] at hstep
    have hassoc := TotalPath.mul?_assoc
      (TotalPath.ofHom (Γ.arrowOfAngle ((Γ.σ ^ (a + b)) h) (Γ.not_isTruncated_σ_pow ht (a + b))))
      (Γ.orbitTotalPath ((Γ.σ ^ a) h) (Γ.not_isTruncated_σ_pow ht a) b) (Γ.orbitTotalPath h ht a)
    rw [hstep, Option.bind_some, ih, Option.bind_some, Γ.orbitTotalPath_succ h ht (a + b)] at hassoc
    rwa [← Nat.add_assoc]

/-- Arrow list decomposition of `Γ.orbitTotalPath h ht m` as the $m$-element list of arrows
indexed by $\sigma^i(h)$ for $0 \le i < m$. -/
lemma toTotalList_orbitTotalPath (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : (m : ℕ) → (Γ.orbitTotalPath h ht m).toTotalList =
      List.ofFn fun i : Fin m ↦
        Γ.arrowTotalEquiv.symm ⟨(Γ.σ ^ (i : ℕ)) h, Γ.not_isTruncated_σ_pow ht i⟩
  | 0 => by rw [orbitTotalPath_zero, TotalPath.toTotalList_nil, List.ofFn_zero]
  | m + 1 => by
    rw [TotalPath.toTotalList_mul? (Γ.orbitTotalPath_succ h ht m),
      toTotalList_orbitTotalPath Γ h ht m, TotalPath.toTotalList_ofHom, List.ofFn_succ',
      List.concat_eq_append]; rfl

/-- A bundled arrow $\tau$ occurs in $C(h, m)$ iff its angle equals $\sigma^j(h)$ for some
$j < m$. -/
lemma containsArrow_orbitTotalPath_iff (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) (τ : Quiver.Total Γ.QuiverVertex) :
    TotalPath.ContainsArrow τ (Γ.orbitTotalPath h ht m) ↔ ∃ j < m, τ.hom.angle = (Γ.σ ^ j) h := by
  rw [TotalPath.containsArrow_iff_mem_toTotalList, toTotalList_orbitTotalPath, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, (Γ.total_eq_iff_angle_eq.mp hi).symm⟩,
    fun ⟨j, hj, ha⟩ ↦ ⟨⟨j, hj⟩, Γ.total_eq_iff_angle_eq.mpr ha.symm⟩⟩

/-- Every arrow occurring in $C(h, m)$ lies at the same vertex $s(h)$ and has the same special
cycle length $\ell(h)$. -/
lemma s_eq_and_specialCycleLength_eq_of_containsArrow_orbitTotalPath
    (Γ : BrauerConfiguration H) {h : H} {ht : ¬ Γ.IsTruncated (Γ.s h)} {m : ℕ}
    {τ : Quiver.Total Γ.QuiverVertex} (hmem : TotalPath.ContainsArrow τ (Γ.orbitTotalPath h ht m)) :
    Γ.s τ.hom.angle = Γ.s h ∧ Γ.specialCycleLength τ.hom.angle = Γ.specialCycleLength h := by
  obtain ⟨j, -, ha⟩ := (Γ.containsArrow_orbitTotalPath_iff h ht m τ).mp hmem
  rw [ha, Γ.s_σ_pow, Γ.specialCycleLength_σ_pow]; exact ⟨rfl, rfl⟩

/-- Uniqueness of positive-length orbit paths: if $m_1 \ge 1$ and $C(h_1, m_1) = C(h_2, m_2)$,
then $h_1 = h_2$ and $m_1 = m_2$. -/
theorem orbitTotalPath_inj_of_pos (Γ : BrauerConfiguration H) {h₁ h₂ : H}
    {ht₁ : ¬ Γ.IsTruncated (Γ.s h₁)} {ht₂ : ¬ Γ.IsTruncated (Γ.s h₂)} {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (heq : Γ.orbitTotalPath h₁ ht₁ m₁ = Γ.orbitTotalPath h₂ ht₂ m₂) :
    h₁ = h₂ ∧ m₁ = m₂ := by
  have hm : m₁ = m₂ := by
    simpa only [length_orbitTotalPath] using
      congrArg (fun x : TotalPath Γ.QuiverVertex ↦ x.2.2.length) heq
  subst hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₁.ne'
  have hhead := congrArg
    (fun x : TotalPath Γ.QuiverVertex ↦ x.toTotalList[0]?.map (·.hom.angle)) heq
  simp only [toTotalList_orbitTotalPath, List.ofFn_succ, List.getElem?_cons_zero, Option.map_some,
    Fin.val_zero, arrowTotalEquiv_symm_apply] at hhead
  exact ⟨Option.some.inj hhead, rfl⟩

/-- The *special $h$-cycle* $C_h = C(h, \ell(h))$ at $[h]$ in `TotalPath Γ.QuiverVertex`. -/
noncomputable def specialCycleTotalPath (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : TotalPath Γ.QuiverVertex :=
  Γ.orbitTotalPath h ht (Γ.specialCycleLength h)

/-- Definitional unfolding of `BrauerConfiguration.specialCycleTotalPath`. -/
lemma specialCycleTotalPath_def (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.specialCycleTotalPath h ht = Γ.orbitTotalPath h ht (Γ.specialCycleLength h) := rfl

/-- The source vertex of `Γ.specialCycleTotalPath h ht` is `Γ.qVertex h`. -/
@[simp, grind =] lemma specialCycleTotalPath_fst (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : (Γ.specialCycleTotalPath h ht).1 = Γ.qVertex h := rfl

/-- The target vertex of `Γ.specialCycleTotalPath h ht` is `Γ.qVertex h`. -/
@[simp, grind =] lemma specialCycleTotalPath_snd_fst (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : (Γ.specialCycleTotalPath h ht).2.1 = Γ.qVertex h := by
  rw [specialCycleTotalPath_def, orbitTotalPath_snd_fst, Γ.σ_pow_specialCycleLength_apply]

/-- The length of `Γ.specialCycleTotalPath h ht` equals `Γ.specialCycleLength h`. -/
@[simp, grind =] lemma length_specialCycleTotalPath (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    (Γ.specialCycleTotalPath h ht).2.2.length = Γ.specialCycleLength h :=
  Γ.length_orbitTotalPath h ht (Γ.specialCycleLength h)

/-- The $(\ell(h) + 1)$-step post-cycle orbit path $C(h, \ell(h) + 1) = \alpha_h C_h$. -/
noncomputable def specialCycleArrowTotalPath (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : TotalPath Γ.QuiverVertex :=
  Γ.orbitTotalPath h ht (Γ.specialCycleLength h + 1)

/-- Definitional unfolding of `BrauerConfiguration.specialCycleArrowTotalPath`. -/
lemma specialCycleArrowTotalPath_def (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.specialCycleArrowTotalPath h ht = Γ.orbitTotalPath h ht (Γ.specialCycleLength h + 1) := rfl

/-- The source vertex of `Γ.specialCycleArrowTotalPath h ht` is `Γ.qVertex h`. -/
@[simp, grind =] lemma specialCycleArrowTotalPath_fst (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : (Γ.specialCycleArrowTotalPath h ht).1 = Γ.qVertex h := rfl

/-- The target vertex of `Γ.specialCycleArrowTotalPath h ht` is `Γ.qVertex (Γ.σ h)`. -/
@[simp, grind =] lemma specialCycleArrowTotalPath_snd_fst (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    (Γ.specialCycleArrowTotalPath h ht).2.1 = Γ.qVertex (Γ.σ h) := by
  rw [specialCycleArrowTotalPath_def, orbitTotalPath_snd_fst, pow_succ', Equiv.Perm.mul_apply,
    Γ.σ_pow_specialCycleLength_apply]

/-- The length of `Γ.specialCycleArrowTotalPath h ht` equals `Γ.specialCycleLength h + 1`. -/
@[simp, grind =] lemma length_specialCycleArrowTotalPath (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    (Γ.specialCycleArrowTotalPath h ht).2.2.length = Γ.specialCycleLength h + 1 :=
  Γ.length_orbitTotalPath h ht (Γ.specialCycleLength h + 1)
end OrbitPathsAndSpecialCycles

section PathAlgebraOrbitAndRelations
variable {H : Type*}

section Semiring
variable (k : Type*) [Semiring k]

/-- In $k Q_\Gamma$, the $0$-step orbit path $C(h, 0)$ is the vertex idempotent $e_{[h]}$. -/
theorem ofPath_orbitTotalPath_zero (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    (ofPath (Γ.orbitTotalPath h ht 0) : pathAlgebra k Γ.QuiverVertex) =
      vertexIdempotent k (Γ.qVertex h) := by
  rw [orbitTotalPath_zero, TotalPath.nil_def, vertexIdempotent_eq_ofPath]

/-- In $k Q_\Gamma$, the $1$-step orbit path $C(h, 1)$ is the arrow element $\alpha_h$. -/
lemma ofPath_orbitTotalPath_one (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    (ofPath (Γ.orbitTotalPath h ht 1) : pathAlgebra k Γ.QuiverVertex) =
      ofArrow (Γ.arrowOfAngle h ht) := by
  rw [orbitTotalPath_one, TotalPath.ofHom_def, ofArrow_eq_ofPath]

/-- Operator-order recursion $C(h, m + 1) = \alpha_{\sigma^m(h)} C(h, m)$ in $k Q_\Gamma$. -/
theorem ofPath_orbitTotalPath_succ (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) :
    (ofPath (Γ.orbitTotalPath h ht (m + 1)) : pathAlgebra k Γ.QuiverVertex) =
      ofArrow (Γ.arrowOfAngle ((Γ.σ ^ m) h) (Γ.not_isTruncated_σ_pow ht m)) *
        ofPath (Γ.orbitTotalPath h ht m) := by
  rw [ofArrow_eq_ofPath, ← TotalPath.ofHom_def, ofPath_mul_ofPath, Γ.orbitTotalPath_succ h ht m,
    Option.elim_some]

/-- Operator-order addition law $C(h, a + b) = C(\sigma^a(h), b)\, C(h, a)$ in $k Q_\Gamma$. -/
theorem ofPath_orbitTotalPath_add (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (a b : ℕ) :
    (ofPath (Γ.orbitTotalPath h ht (a + b)) : pathAlgebra k Γ.QuiverVertex) =
      ofPath (Γ.orbitTotalPath ((Γ.σ ^ a) h) (Γ.not_isTruncated_σ_pow ht a) b) *
        ofPath (Γ.orbitTotalPath h ht a) := by
  rw [ofPath_mul_ofPath, Γ.orbitTotalPath_add h ht a b, Option.elim_some]

/-- Path-algebra element $C_h = C(h, \ell(h)) \in e_{[h]}(k Q_\Gamma)e_{[h]}$ representing the
special $h$-cycle. -/
noncomputable def specialCycleElem (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : pathAlgebra k Γ.QuiverVertex :=
  ofPath (Γ.specialCycleTotalPath h ht)

/-- Definitional unfolding of `BrauerConfiguration.specialCycleElem`. -/
lemma specialCycleElem_def (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.specialCycleElem k h ht = ofPath (Γ.specialCycleTotalPath h ht) := rfl

/-- Left multiplication of `Γ.specialCycleElem k h ht` by $e_{[h]}$ fixes it. -/
@[simp] lemma vertexIdempotent_mul_specialCycleElem (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    vertexIdempotent k (Γ.qVertex h) * Γ.specialCycleElem k h ht = Γ.specialCycleElem k h ht := by
  rw [specialCycleElem_def, ofPath_eq_single, ← Γ.specialCycleTotalPath_snd_fst h ht,
    vertexIdempotent_mul_single]

/-- Right multiplication of `Γ.specialCycleElem k h ht` by $e_{[h]}$ fixes it. -/
@[simp] lemma specialCycleElem_mul_vertexIdempotent (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.specialCycleElem k h ht * vertexIdempotent k (Γ.qVertex h) = Γ.specialCycleElem k h ht :=
  ofPath_mul_vertexIdempotent _

/-- Type 2 generating relation element $C(h, \ell(h) + 1) = \alpha_h C_h$ in $k Q_\Gamma$. -/
noncomputable def type2RelElem (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : pathAlgebra k Γ.QuiverVertex :=
  ofPath (Γ.specialCycleArrowTotalPath h ht)

/-- Definitional unfolding of `BrauerConfiguration.type2RelElem`. -/
lemma type2RelElem_def (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.type2RelElem k h ht = ofPath (Γ.specialCycleArrowTotalPath h ht) := rfl

/-- Operator-order factorization $\mathrm{type2RelElem} = \alpha_h C_h$ in $k Q_\Gamma$. -/
theorem type2RelElem_eq_mul (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.type2RelElem k h ht = ofArrow (Γ.arrowOfAngle h ht) * Γ.specialCycleElem k h ht := by
  rw [type2RelElem_def, specialCycleArrowTotalPath_def, Γ.ofPath_orbitTotalPath_succ k h ht,
    ofArrow_eq_ofPath, ← TotalPath.ofHom_def,
    Γ.ofHom_arrowOfAngle_congr (Γ.σ_pow_specialCycleLength_apply h) _ ht, TotalPath.ofHom_def,
    ← ofArrow_eq_ofPath, ← specialCycleTotalPath_def, ← specialCycleElem_def]

private lemma specialCycleElem_mul_ofArrow_eq_type2RelElem (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.specialCycleElem k (Γ.σ h) (Γ.not_isTruncated_σ ht) * ofArrow (Γ.arrowOfAngle h ht) =
      Γ.type2RelElem k h ht := by
  rw [type2RelElem_def, specialCycleArrowTotalPath_def, Nat.add_comm _ 1,
    Γ.ofPath_orbitTotalPath_add k h ht 1 (Γ.specialCycleLength h),
    Γ.ofPath_orbitTotalPath_one k h ht]
  congr 1; rw [specialCycleElem_def, specialCycleTotalPath_def, Γ.specialCycleLength_σ h]
  exact congrArg ofPath (Γ.orbitTotalPath_congr_angle (pow_one Γ.σ ▸ rfl) (Γ.not_isTruncated_σ ht)
    (Γ.not_isTruncated_σ_pow ht 1) (Γ.specialCycleLength h)).symm

/-- Type 3 generating relation element $\beta \alpha$ for composable arrows in $Q_\Gamma$. -/
noncomputable def type3RelElem (Γ : BrauerConfiguration H) {u m v : Γ.QuiverVertex}
    (α : u ⟶ m) (β : m ⟶ v) : pathAlgebra k Γ.QuiverVertex :=
  ofPath ⟨u, v, α.toPath.comp β.toPath⟩

/-- Definitional unfolding of `BrauerConfiguration.type3RelElem`. -/
lemma type3RelElem_def (Γ : BrauerConfiguration H) {u m v : Γ.QuiverVertex}
    (α : u ⟶ m) (β : m ⟶ v) : Γ.type3RelElem k α β = ofPath ⟨u, v, α.toPath.comp β.toPath⟩ := rfl

/-- Operator-order factorization $\mathrm{type3RelElem}(\alpha, \beta) = \beta \alpha$ in
$k Q_\Gamma$. -/
theorem type3RelElem_eq_mul (Γ : BrauerConfiguration H) {u m v : Γ.QuiverVertex}
    (α : u ⟶ m) (β : m ⟶ v) : Γ.type3RelElem k α β = ofArrow β * ofArrow α := by
  rw [type3RelElem_def, ofArrow_eq_ofPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]

/-- Set of Type 2 (post-cycle annihilation) generating relations in $k Q_\Gamma$. -/
def type2RelationSet (Γ : BrauerConfiguration H) : Set (pathAlgebra k Γ.QuiverVertex) :=
  {x | ∃ (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)), x = Γ.type2RelElem k h ht}

/-- Membership characterization for `BrauerConfiguration.type2RelationSet`. -/
@[simp, grind =] lemma mem_type2RelationSet_iff (Γ : BrauerConfiguration H)
    {x : pathAlgebra k Γ.QuiverVertex} : x ∈ Γ.type2RelationSet k ↔
      ∃ (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)), x = Γ.type2RelElem k h ht := Iff.rfl

/-- Set of Type 3 (off-orbit two-arrow monomial) generating relations in $k Q_\Gamma$. -/
def type3RelationSet (Γ : BrauerConfiguration H) : Set (pathAlgebra k Γ.QuiverVertex) :=
  {x | ∃ (u m v : Γ.QuiverVertex) (α : u ⟶ m) (β : m ⟶ v),
    β.angle ≠ Γ.σ α.angle ∧ x = Γ.type3RelElem k α β}

/-- Membership characterization for `BrauerConfiguration.type3RelationSet`. -/
@[simp, grind =] lemma mem_type3RelationSet_iff (Γ : BrauerConfiguration H)
    {x : pathAlgebra k Γ.QuiverVertex} : x ∈ Γ.type3RelationSet k ↔
      ∃ (u m v : Γ.QuiverVertex) (α : u ⟶ m) (β : m ⟶ v),
        β.angle ≠ Γ.σ α.angle ∧ x = Γ.type3RelElem k α β := Iff.rfl
end Semiring

section Ring
variable (k : Type*) [Ring k]

/-- Type 1 generating relation element $C_h - C_{h'}$ in $k Q_\Gamma$. -/
noncomputable def type1RelElem (Γ : BrauerConfiguration H) (h h' : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (ht' : ¬ Γ.IsTruncated (Γ.s h')) :
    pathAlgebra k Γ.QuiverVertex := Γ.specialCycleElem k h ht - Γ.specialCycleElem k h' ht'

/-- Definitional unfolding of `BrauerConfiguration.type1RelElem`. -/
lemma type1RelElem_def (Γ : BrauerConfiguration H) (h h' : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (ht' : ¬ Γ.IsTruncated (Γ.s h')) :
    Γ.type1RelElem k h h' ht ht' = Γ.specialCycleElem k h ht - Γ.specialCycleElem k h' ht' := rfl

/-- Set of Type 1 (special-cycle equivalence) generating relations in $k Q_\Gamma$. -/
def type1RelationSet (Γ : BrauerConfiguration H) : Set (pathAlgebra k Γ.QuiverVertex) :=
  {x | ∃ (h h' : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) (ht' : ¬ Γ.IsTruncated (Γ.s h')),
    Γ.polygonOf h = Γ.polygonOf h' ∧ x = Γ.type1RelElem k h h' ht ht'}

/-- Membership characterization for `BrauerConfiguration.type1RelationSet`. -/
@[simp, grind =] lemma mem_type1RelationSet_iff (Γ : BrauerConfiguration H)
    {x : pathAlgebra k Γ.QuiverVertex} : x ∈ Γ.type1RelationSet k ↔
      ∃ (h h' : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) (ht' : ¬ Γ.IsTruncated (Γ.s h')),
        Γ.polygonOf h = Γ.polygonOf h' ∧ x = Γ.type1RelElem k h h' ht ht' := Iff.rfl

/-- Generating relation set $\rho_\Gamma \subseteq k Q_\Gamma$ of Type 1, 2, and 3 relations. -/
def brauerRelationSet (Γ : BrauerConfiguration H) : Set (pathAlgebra k Γ.QuiverVertex) :=
  Γ.type1RelationSet k ∪ Γ.type2RelationSet k ∪ Γ.type3RelationSet k

/-- Definitional unfolding of `BrauerConfiguration.brauerRelationSet`. -/
lemma brauerRelationSet_def (Γ : BrauerConfiguration H) :
    Γ.brauerRelationSet k = Γ.type1RelationSet k ∪ Γ.type2RelationSet k ∪ Γ.type3RelationSet k :=
  rfl

/-- Membership characterization for `BrauerConfiguration.brauerRelationSet`. -/
@[simp, grind =] lemma mem_brauerRelationSet_iff (Γ : BrauerConfiguration H)
    {x : pathAlgebra k Γ.QuiverVertex} : x ∈ Γ.brauerRelationSet k ↔
      (x ∈ Γ.type1RelationSet k ∨ x ∈ Γ.type2RelationSet k) ∨ x ∈ Γ.type3RelationSet k := Iff.rfl

/-- Two-sided ideal $\langle \rho_\Gamma \rangle \trianglelefteq k Q_\Gamma$ generated by
$\rho_\Gamma$, packaged as a `TwoSidedIdeal` for arbitrary $H$. -/
noncomputable def brauerTwoSidedIdeal (Γ : BrauerConfiguration H) :
    TwoSidedIdeal (pathAlgebra k Γ.QuiverVertex) := TwoSidedIdeal.span (Γ.brauerRelationSet k)

/-- Definitional unfolding of `BrauerConfiguration.brauerTwoSidedIdeal`. -/
lemma brauerTwoSidedIdeal_def (Γ : BrauerConfiguration H) :
    Γ.brauerTwoSidedIdeal k = TwoSidedIdeal.span (Γ.brauerRelationSet k) := rfl

/-- The generating relation set $\rho_\Gamma$ is contained in `Γ.brauerTwoSidedIdeal k`. -/
lemma brauerRelationSet_subset_brauerTwoSidedIdeal (Γ : BrauerConfiguration H) :
    Γ.brauerRelationSet k ⊆ Γ.brauerTwoSidedIdeal k := TwoSidedIdeal.subset_span

/-- Every Type 2 relation element belongs to `Γ.brauerTwoSidedIdeal k`. -/
lemma type2RelElem_mem_brauerTwoSidedIdeal (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : Γ.type2RelElem k h ht ∈ Γ.brauerTwoSidedIdeal k :=
  Γ.brauerRelationSet_subset_brauerTwoSidedIdeal k (Or.inl (Or.inr ⟨h, ht, rfl⟩))

/-- Every off-orbit Type 3 relation element belongs to `Γ.brauerTwoSidedIdeal k`. -/
lemma type3RelElem_mem_brauerTwoSidedIdeal (Γ : BrauerConfiguration H) {u m v : Γ.QuiverVertex}
    (α : u ⟶ m) (β : m ⟶ v) (hne : β.angle ≠ Γ.σ α.angle) :
    Γ.type3RelElem k α β ∈ Γ.brauerTwoSidedIdeal k :=
  Γ.brauerRelationSet_subset_brauerTwoSidedIdeal k (Or.inr ⟨u, m, v, α, β, hne, rfl⟩)
end Ring
end PathAlgebraOrbitAndRelations

section PathTrichotomy
variable {H : Type*}

/-- An indexed path $w \in \mathcal{P}(Q_\Gamma)$ *contains a Type 3 factor* if it contains an
off-orbit two-arrow subpath $\beta \alpha$ with $\beta.\mathrm{angle} \neq
\sigma(\alpha.\mathrm{angle})$. -/
def HasType3Factor (Γ : BrauerConfiguration H) (w : TotalPath Γ.QuiverVertex) : Prop :=
  ∃ (u m v : Γ.QuiverVertex) (α : u ⟶ m) (β : m ⟶ v),
    β.angle ≠ Γ.σ α.angle ∧ TotalPath.IsSubpath ⟨u, v, α.toPath.comp β.toPath⟩ w

/-- Definitional unfolding of `BrauerConfiguration.HasType3Factor`. -/
lemma hasType3Factor_def (Γ : BrauerConfiguration H) (w : TotalPath Γ.QuiverVertex) :
    Γ.HasType3Factor w = ∃ (u m v : Γ.QuiverVertex) (α : u ⟶ m) (β : m ⟶ v),
      β.angle ≠ Γ.σ α.angle ∧ TotalPath.IsSubpath ⟨u, v, α.toPath.comp β.toPath⟩ w := rfl

/-- Definitional characterization of `BrauerConfiguration.HasType3Factor`. -/
@[simp, grind =] lemma hasType3Factor_iff (Γ : BrauerConfiguration H)
    {w : TotalPath Γ.QuiverVertex} : Γ.HasType3Factor w ↔
      ∃ (u m v : Γ.QuiverVertex) (α : u ⟶ m) (β : m ⟶ v),
        β.angle ≠ Γ.σ α.angle ∧ TotalPath.IsSubpath ⟨u, v, α.toPath.comp β.toPath⟩ w := Iff.rfl

/-- No stationary path `TotalPath.nil u` contains a Type 3 factor. -/
lemma not_hasType3Factor_nil (Γ : BrauerConfiguration H) (u : Γ.QuiverVertex) :
    ¬ Γ.HasType3Factor (TotalPath.nil u) := by
  rintro ⟨_, _, _, _, _, -, hsub⟩; have h := hsub.length_le; simp at h

/-- `BrauerConfiguration.HasType3Factor` is upward closed under `TotalPath.IsSubpath`. -/
lemma HasType3Factor.of_isSubpath {Γ : BrauerConfiguration H} {w₁ w₂ : TotalPath Γ.QuiverVertex}
    (hw₁ : Γ.HasType3Factor w₁) (hsub : TotalPath.IsSubpath w₁ w₂) : Γ.HasType3Factor w₂ :=
  let ⟨u, m, v, α, β, hne, h⟩ := hw₁; ⟨u, m, v, α, β, hne, h.trans hsub⟩

/-- Every off-orbit two-arrow composite path $\beta \alpha$ contains a Type 3 factor. -/
theorem hasType3Factor_type3 (Γ : BrauerConfiguration H) {u m v : Γ.QuiverVertex}
    (α : u ⟶ m) (β : m ⟶ v) (hne : β.angle ≠ Γ.σ α.angle) :
    Γ.HasType3Factor ⟨u, v, α.toPath.comp β.toPath⟩ := ⟨u, m, v, α, β, hne, .refl _⟩

/-- No orbit path $C(h, m)$ contains a Type 3 factor. -/
theorem not_hasType3Factor_orbitTotalPath (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) : ¬ Γ.HasType3Factor (Γ.orbitTotalPath h ht m) := by
  rintro ⟨u, m', v, α, β, hne, hsub⟩
  obtain ⟨l₁, l₂, hl⟩ := TotalPath.toTotalList_isInfix_of_isSubpath hsub
  simp only [TotalPath.toTotalList_mk, Quiver.Path.toTotalList_comp, Quiver.Path.toTotalList_toPath,
    List.cons_append, List.nil_append, List.append_assoc, toTotalList_orbitTotalPath] at hl
  have hlen := congrArg List.length hl
  simp only [List.length_append, List.length_cons, List.length_ofFn] at hlen
  let j := l₁.length; have hj : j < m := by omega
  have hj1 : j + 1 < m := by omega
  have h₀ := congrArg (fun l : List (Quiver.Total Γ.QuiverVertex) ↦ l[j]?) hl
  have h₁ := congrArg (fun l : List (Quiver.Total Γ.QuiverVertex) ↦ l[j + 1]?) hl
  rw [List.getElem?_append_right (Nat.le_refl j), Nat.sub_self, List.getElem?_cons_zero,
    List.getElem?_ofFn, dite_eq_left hj] at h₀
  rw [List.getElem?_append_right (by omega : l₁.length ≤ j + 1),
    show j + 1 - l₁.length = 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.getElem?_ofFn, dite_eq_left hj1] at h₁
  have hα : α.angle = (Γ.σ ^ j) h := Γ.total_eq_iff_angle_eq.mp (Option.some.inj h₀)
  have hβ : β.angle = (Γ.σ ^ (j + 1)) h := Γ.total_eq_iff_angle_eq.mp (Option.some.inj h₁)
  rw [hβ, pow_succ', Equiv.Perm.mul_apply, ← hα] at hne; exact hne rfl

/-- **Path trichotomy on $Q_\Gamma$**: every directed path $w \in \mathcal{P}(Q_\Gamma)$ is either
the stationary path $e_{w.1}$ of length $0$, a positive-length orbit path $C(h, \ell(w))$ for a
non-truncated angle $h \in H$, or a path containing a Type 3 factor. -/
theorem orbitTotalPath_or_hasType3Factor (Γ : BrauerConfiguration H)
    (w : TotalPath Γ.QuiverVertex) :
    w = TotalPath.nil w.1 ∨
      (∃ (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)),
        0 < w.2.2.length ∧ w = Γ.orbitTotalPath h ht w.2.2.length) ∨
      Γ.HasType3Factor w := by
  classical
  rcases w with ⟨u, v, p⟩
  induction p with
  | nil => exact Or.inl (TotalPath.nil_def u).symm
  | @cons m' v p' e ih =>
    let w' : TotalPath Γ.QuiverVertex := ⟨u, m', p'⟩
    have hmul : (TotalPath.ofHom e).mul? w' = some ⟨u, v, p'.cons e⟩ := by
      rw [TotalPath.ofHom_def, TotalPath.mul?_mk, Quiver.Path.comp_toPath_eq_cons]
    rcases ih with hnil | ⟨h₀, ht₀, hpos, horb⟩ | htype3
    · have hlen0 : p'.length = 0 := by
        simpa using congrArg (fun x : TotalPath Γ.QuiverVertex ↦ x.2.2.length) hnil
      obtain rfl : u = m' := p'.eq_of_length_zero hlen0
      obtain rfl : p' = Quiver.Path.nil := p'.eq_nil_of_length_zero hlen0
      refine Or.inr (Or.inl ⟨e.angle, e.not_isTruncated, by simp, ?_⟩)
      simp only [Quiver.Path.length_cons, Quiver.Path.length_nil, Nat.zero_add, orbitTotalPath_one]
      exact (TotalPath.ofHom_def e).symm.trans (Γ.ofHom_eq_ofHom_arrowOfAngle e)
    · by_cases he : e.angle = (Γ.σ ^ w'.2.2.length) h₀
      · refine Or.inr (Or.inl ⟨h₀, ht₀, by simp, ?_⟩)
        have he_hom := (Γ.ofHom_eq_ofHom_arrowOfAngle e).trans
          (Γ.ofHom_arrowOfAngle_congr he e.not_isTruncated
            (Γ.not_isTruncated_σ_pow ht₀ w'.2.2.length))
        have hstep := Γ.orbitTotalPath_succ h₀ ht₀ w'.2.2.length
        rw [← he_hom, ← horb, hmul] at hstep
        simpa only [Quiver.Path.length_cons] using Option.some.inj hstep
      · refine Or.inr (Or.inr ?_)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hk' : w'.2.2.length = k + 1 := hk
        have hw'_orb : w' = Γ.orbitTotalPath h₀ ht₀ (k + 1) := by simpa only [← hk'] using horb
        have hprev := Γ.orbitTotalPath_succ h₀ ht₀ k
        have hm' : m' = Γ.qVertex (Γ.σ ((Γ.σ ^ k) h₀)) := by
          have h21 := congrArg (fun x : TotalPath Γ.QuiverVertex ↦ x.2.1) hw'_orb
          simpa only [orbitTotalPath_snd_fst, pow_succ', Equiv.Perm.mul_apply] using h21
        rw [← hw'_orb] at hprev
        let α : Γ.qVertex ((Γ.σ ^ k) h₀) ⟶ m' :=
          ⟨(Γ.σ ^ k) h₀, Γ.not_isTruncated_σ_pow ht₀ k, rfl, hm'.symm⟩
        rw [← Γ.ofHom_eq_ofHom_arrowOfAngle α] at hprev
        have hassoc := TotalPath.mul?_assoc (TotalPath.ofHom e) (TotalPath.ofHom α)
          (Γ.orbitTotalPath h₀ ht₀ k)
        have hpair : (TotalPath.ofHom e).mul? (TotalPath.ofHom α) =
            some ⟨Γ.qVertex ((Γ.σ ^ k) h₀), v, α.toPath.comp e.toPath⟩ := by
          rw [TotalPath.ofHom_def, TotalPath.ofHom_def, TotalPath.mul?_mk]
        rw [hprev, Option.bind_some, hmul, hpair, Option.bind_some] at hassoc
        have hne : e.angle ≠ Γ.σ α.angle := fun hc ↦ he (by rw [hk', pow_succ']; exact hc)
        exact (Γ.hasType3Factor_type3 α e hne).of_isSubpath
          (TotalPath.isSubpath_of_mul?_eq_some_left (.refl _) hassoc)
    · exact Or.inr (Or.inr (htype3.of_isSubpath
        (TotalPath.isSubpath_of_mul?_eq_some_right (.refl _) hmul)))

/-- Every positive-length path in $Q_\Gamma$ is either an orbit path $C(h, \ell(w))$ for some
non-truncated angle $h$ or contains a Type 3 factor. -/
lemma exists_orbitTotalPath_or_hasType3Factor_of_length_pos (Γ : BrauerConfiguration H)
    {w : TotalPath Γ.QuiverVertex} (hw : 0 < w.2.2.length) :
    (∃ (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)), w = Γ.orbitTotalPath h ht w.2.2.length) ∨
      Γ.HasType3Factor w := by
  rcases Γ.orbitTotalPath_or_hasType3Factor w with hnil | ⟨h, ht, -, horb⟩ | htype3
  · exfalso
    have h0 := congrArg (fun x : TotalPath Γ.QuiverVertex ↦ x.2.2.length) hnil
    simp only [TotalPath.length_nil] at h0; omega
  · exact Or.inl ⟨h, ht, horb⟩
  · exact Or.inr htype3
end PathTrichotomy

section Type3TwoSidedIdeal
variable (k : Type*) [Ring k] {H : Type*}
private lemma ofPath_mem_twoSidedIdeal_of_isSubpath (Γ : BrauerConfiguration H)
    {I : TwoSidedIdeal (pathAlgebra k Γ.QuiverVertex)} {r w : TotalPath Γ.QuiverVertex}
    (hr : ofPath r ∈ I) (hsub : TotalPath.IsSubpath r w) : ofPath w ∈ I := by
  obtain ⟨q, p, hqp⟩ := TotalPath.isSubpath_iff.mp hsub
  obtain ⟨z, hqr, hzp⟩ := Option.bind_eq_some_iff.mp hqp
  have hz : (ofPath q : pathAlgebra k _) * ofPath r = ofPath z := by simp [ofPath_mul_ofPath, hqr]
  have hw : (ofPath z : pathAlgebra k _) * ofPath p = ofPath w := by simp [ofPath_mul_ofPath, hzp]
  rw [← hw, ← hz]; exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hr)

/-- Every path containing a Type 3 factor lies in $I_\Gamma$ for arbitrary $H$ and ring $k$. -/
theorem ofPath_mem_brauerTwoSidedIdeal_of_hasType3Factor (Γ : BrauerConfiguration H)
    {w : TotalPath Γ.QuiverVertex} (hw : Γ.HasType3Factor w) : ofPath w ∈ Γ.brauerTwoSidedIdeal k :=
  let ⟨_, _, _, α, β, hne, hsub⟩ := hw
  Γ.ofPath_mem_twoSidedIdeal_of_isSubpath k (Γ.type3RelElem_mem_brauerTwoSidedIdeal k α β hne) hsub
end Type3TwoSidedIdeal

section BrauerIdealAndAlgebra
variable (k : Type*) [CommRing k] {H : Type*} [Finite H]
/-- The Brauer relation ideal $I_\Gamma = \langle \rho_\Gamma \rangle$ in $k Q_\Gamma$. -/
noncomputable def brauerIdeal (Γ : BrauerConfiguration H) :
    Ideal (pathAlgebra k Γ.QuiverVertex) := (Γ.brauerTwoSidedIdeal k).asIdeal

/-- Definitional unfolding of `BrauerConfiguration.brauerIdeal`. -/
lemma brauerIdeal_def (Γ : BrauerConfiguration H) :
    Γ.brauerIdeal k = (Γ.brauerTwoSidedIdeal k).asIdeal := rfl

/-- Two-sidedness instance on `BrauerConfiguration.brauerIdeal`. -/
instance instIsTwoSidedBrauerIdeal (Γ : BrauerConfiguration H) : (Γ.brauerIdeal k).IsTwoSided :=
  inferInstanceAs (Γ.brauerTwoSidedIdeal k).asIdeal.IsTwoSided

/-- The generating relation set $\rho_\Gamma$ is contained in `Γ.brauerIdeal k`. -/
lemma brauerRelationSet_subset_brauerIdeal (Γ : BrauerConfiguration H) :
    Γ.brauerRelationSet k ⊆ Γ.brauerIdeal k :=
  fun _ hx ↦ TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hx)

/-- Every Type 1 relation element $C_h - C_{h'}$ with $[h] = [h']$ lies in `Γ.brauerIdeal k`. -/
lemma type1RelElem_mem_brauerIdeal (Γ : BrauerConfiguration H) {h h' : H}
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (ht' : ¬ Γ.IsTruncated (Γ.s h'))
    (hp : Γ.polygonOf h = Γ.polygonOf h') : Γ.type1RelElem k h h' ht ht' ∈ Γ.brauerIdeal k :=
  Γ.brauerRelationSet_subset_brauerIdeal k (Or.inl (Or.inl ⟨h, h', ht, ht', hp, rfl⟩))

/-- Every Type 2 relation element $\alpha_h C_h$ lies in `Γ.brauerIdeal k`. -/
lemma type2RelElem_mem_brauerIdeal (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : Γ.type2RelElem k h ht ∈ Γ.brauerIdeal k :=
  Γ.brauerRelationSet_subset_brauerIdeal k (Or.inl (Or.inr ⟨h, ht, rfl⟩))

/-- Every off-orbit Type 3 relation element $\beta \alpha$ lies in `Γ.brauerIdeal k`. -/
lemma type3RelElem_mem_brauerIdeal (Γ : BrauerConfiguration H) {u m v : Γ.QuiverVertex}
    (α : u ⟶ m) (β : m ⟶ v) (hne : β.angle ≠ Γ.σ α.angle) :
    Γ.type3RelElem k α β ∈ Γ.brauerIdeal k :=
  Γ.brauerRelationSet_subset_brauerIdeal k (Or.inr ⟨u, m, v, α, β, hne, rfl⟩)

/-- A $k$-linear map out of $k Q_\Gamma$ vanishes on $I_\Gamma$ iff it vanishes on every two-sided
path multiple $q r p$ of a generator $r \in \rho_\Gamma$. -/
theorem brauerIdeal_le_ker_iff {M : Type*} [AddCommGroup M] [Module k M]
    (Γ : BrauerConfiguration H) (φ : pathAlgebra k Γ.QuiverVertex →ₗ[k] M) :
    (∀ x ∈ Γ.brauerIdeal k, φ x = 0) ↔ ∀ (q p : TotalPath Γ.QuiverVertex),
      ∀ r ∈ Γ.brauerRelationSet k, φ (ofPath q * r * ofPath p) = 0 := by
  refine ⟨fun h q p r hr ↦ h _ (Ideal.IsTwoSided.mul_mem_of_left _
    ((Γ.brauerIdeal k).mul_mem_left _ (Γ.brauerRelationSet_subset_brauerIdeal k hr))),
    fun h x hx ↦ (TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff
      (s := Γ.brauerRelationSet k) (H := (LinearMap.ker φ).toAddSubgroup)).mpr
      (fun a r hr b ↦ ?_) (TwoSidedIdeal.mem_asIdeal.mp hx)⟩
  change φ (a * r * b) = 0
  induction a using PathAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => simp only [add_mul, map_add, ha₁, ha₂, add_zero]
  | single q c =>
    induction b using PathAlgebra.induction_linear with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ => simp only [mul_add, map_add, hb₁, hb₂, add_zero]
    | single p d =>
      rw [single_eq_smul_ofPath, single_eq_smul_ofPath, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, map_smul, map_smul, h q p r hr, smul_zero, smul_zero]

/-- Every path containing a Type 3 factor maps into the Brauer ideal $I_\Gamma$. -/
theorem ofPath_mem_brauerIdeal_of_hasType3Factor (Γ : BrauerConfiguration H)
    {w : TotalPath Γ.QuiverVertex} (hw : Γ.HasType3Factor w) : ofPath w ∈ Γ.brauerIdeal k :=
  TwoSidedIdeal.mem_asIdeal.mpr (Γ.ofPath_mem_brauerTwoSidedIdeal_of_hasType3Factor k hw)

/-- Every orbit path $C(h, m)$ of length $m > \ell(h)$ lies in the Brauer ideal $I_\Gamma$. -/
theorem ofPath_orbitTotalPath_mem_brauerIdeal_of_gt (Γ : BrauerConfiguration H) {h : H}
    (ht : ¬ Γ.IsTruncated (Γ.s h)) {m : ℕ} (hm : Γ.specialCycleLength h < m) :
    ofPath (Γ.orbitTotalPath h ht m) ∈ Γ.brauerIdeal k := by
  have hm_eq : m = (Γ.specialCycleLength h + 1) + (m - (Γ.specialCycleLength h + 1)) := by omega
  have hpre : TotalPath.IsPrefix (Γ.specialCycleArrowTotalPath h ht) (Γ.orbitTotalPath h ht m) := by
    rw [TotalPath.isPrefix_iff]
    exact ⟨Γ.orbitTotalPath ((Γ.σ ^ (Γ.specialCycleLength h + 1)) h)
      (Γ.not_isTruncated_σ_pow ht (Γ.specialCycleLength h + 1))
      (m - (Γ.specialCycleLength h + 1)), by
      rw [specialCycleArrowTotalPath_def,
        Γ.orbitTotalPath_add h ht (Γ.specialCycleLength h + 1) (m - (Γ.specialCycleLength h + 1)),
        ← hm_eq]⟩
  exact TwoSidedIdeal.mem_asIdeal.mpr (Γ.ofPath_mem_twoSidedIdeal_of_isSubpath k
    (Γ.type2RelElem_mem_brauerTwoSidedIdeal k h ht) (TotalPath.isSubpath_of_isPrefix hpre))

/-- The *pruned Brauer configuration algebra* $\Lambda_\Gamma(k) := k Q_\Gamma / I_\Gamma$. -/
abbrev BrauerAlgebra (Γ : BrauerConfiguration H) : Type _ :=
  pathAlgebra k Γ.QuiverVertex ⧸ Γ.brauerIdeal k

/-- Canonical quotient $k$-algebra homomorphism $\pi_\Gamma : k Q_\Gamma \to \Lambda_\Gamma(k)$. -/
noncomputable def mkQBrauerAlgebra (Γ : BrauerConfiguration H) :
    pathAlgebra k Γ.QuiverVertex →ₐ[k] Γ.BrauerAlgebra k := Ideal.Quotient.mkₐ k (Γ.brauerIdeal k)

/-- Definitional unfolding of `BrauerConfiguration.mkQBrauerAlgebra`. -/
lemma mkQBrauerAlgebra_def (Γ : BrauerConfiguration H) :
    Γ.mkQBrauerAlgebra k = Ideal.Quotient.mkₐ k (Γ.brauerIdeal k) := rfl

/-- Underlying quotient projection of `BrauerConfiguration.mkQBrauerAlgebra`. -/
lemma mkQBrauerAlgebra_eq_mk (Γ : BrauerConfiguration H) (x : pathAlgebra k Γ.QuiverVertex) :
    Γ.mkQBrauerAlgebra k x = Ideal.Quotient.mk (Γ.brauerIdeal k) x := rfl

/-- The quotient homomorphism `BrauerConfiguration.mkQBrauerAlgebra` is surjective. -/
lemma mkQBrauerAlgebra_surjective (Γ : BrauerConfiguration H) :
    Function.Surjective (Γ.mkQBrauerAlgebra k) := Ideal.Quotient.mk_surjective

/-- Kernel characterization of `BrauerConfiguration.mkQBrauerAlgebra`. -/
@[simp] lemma mkQBrauerAlgebra_eq_zero_iff (Γ : BrauerConfiguration H)
    {x : pathAlgebra k Γ.QuiverVertex} : Γ.mkQBrauerAlgebra k x = 0 ↔ x ∈ Γ.brauerIdeal k :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Stationary polygon idempotent coset $\overline{e}_U = \pi_\Gamma(e_U) \in \Lambda_\Gamma(k)$. -/
noncomputable def vertexIdem (Γ : BrauerConfiguration H) (U : Γ.Polygon) : Γ.BrauerAlgebra k :=
  Γ.mkQBrauerAlgebra k (vertexIdempotent k ⟨U⟩)

/-- Definitional unfolding of `BrauerConfiguration.vertexIdem`. -/
lemma vertexIdem_def (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.vertexIdem k U = Γ.mkQBrauerAlgebra k (vertexIdempotent k ⟨U⟩) := rfl

/-- Every polygon idempotent $\overline{e}_U \in \Lambda_\Gamma(k)$ is idempotent. -/
@[simp] lemma vertexIdem_mul_self (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.vertexIdem k U * Γ.vertexIdem k U = Γ.vertexIdem k U := by
  rw [vertexIdem_def, ← map_mul, vertexIdempotent_mul_self]

/-- Distinct polygon idempotents $\overline{e}_U, \overline{e}_V \in \Lambda_\Gamma(k)$ are
orthogonal. -/
@[simp] lemma vertexIdem_mul_of_ne (Γ : BrauerConfiguration H) {U V : Γ.Polygon} (h : U ≠ V) :
    Γ.vertexIdem k U * Γ.vertexIdem k V = 0 := by
  rw [vertexIdem_def, vertexIdem_def, ← map_mul,
    vertexIdempotent_mul_vertexIdempotent_of_ne (fun huv ↦ h (congrArg QuiverVertex.polygon huv)),
    map_zero]

/-- Arrow coset $\overline{\alpha}_h = \pi_\Gamma(\alpha_h) \in \Lambda_\Gamma(k)$. -/
noncomputable def arrowElem (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : Γ.BrauerAlgebra k :=
  Γ.mkQBrauerAlgebra k (ofArrow (Γ.arrowOfAngle h ht))

/-- Definitional unfolding of `BrauerConfiguration.arrowElem`. -/
lemma arrowElem_def (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.arrowElem k h ht = Γ.mkQBrauerAlgebra k (ofArrow (Γ.arrowOfAngle h ht)) := rfl

/-- Orbit-path coset $\overline{C(h, m)} = \pi_\Gamma(C(h, m)) \in \Lambda_\Gamma(k)$. -/
noncomputable def orbitElem (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) : Γ.BrauerAlgebra k :=
  Γ.mkQBrauerAlgebra k (ofPath (Γ.orbitTotalPath h ht m))

/-- Definitional unfolding of `BrauerConfiguration.orbitElem`. -/
lemma orbitElem_def (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) :
    Γ.orbitElem k h ht m = Γ.mkQBrauerAlgebra k (ofPath (Γ.orbitTotalPath h ht m)) := rfl

/-- The $0$-step orbit coset $\overline{C(h, 0)}$ equals the vertex idempotent
$\overline{e}_{[h]}$. -/
@[simp] lemma orbitElem_zero (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.orbitElem k h ht 0 = Γ.vertexIdem k (Γ.polygonOf h) := by
  rw [orbitElem_def, Γ.ofPath_orbitTotalPath_zero k h ht, vertexIdem_def, qVertex_def]

/-- The $1$-step orbit coset $\overline{C(h, 1)}$ equals the arrow coset $\overline{\alpha}_h$. -/
@[simp] lemma orbitElem_one (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.orbitElem k h ht 1 = Γ.arrowElem k h ht := by
  rw [orbitElem_def, Γ.ofPath_orbitTotalPath_one k h ht, arrowElem_def]

/-- Operator-order recursion $\overline{C(h, m + 1)} = \overline{\alpha}_{\sigma^m(h)}
\overline{C(h, m)}$ in $\Lambda_\Gamma(k)$. -/
lemma orbitElem_succ (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) :
    Γ.orbitElem k h ht (m + 1) =
      Γ.arrowElem k ((Γ.σ ^ m) h) (Γ.not_isTruncated_σ_pow ht m) * Γ.orbitElem k h ht m := by
  rw [orbitElem_def, Γ.ofPath_orbitTotalPath_succ k h ht m, map_mul, arrowElem_def, orbitElem_def]

/-- Operator-order addition law $\overline{C(h, a + b)} = \overline{C(\sigma^a(h), b)}\,
\overline{C(h, a)}$ in $\Lambda_\Gamma(k)$. -/
lemma orbitElem_add (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) (a b : ℕ) :
    Γ.orbitElem k h ht (a + b) =
      Γ.orbitElem k ((Γ.σ ^ a) h) (Γ.not_isTruncated_σ_pow ht a) b * Γ.orbitElem k h ht a := by
  rw [orbitElem_def, Γ.ofPath_orbitTotalPath_add k h ht a b, map_mul, orbitElem_def, orbitElem_def]

/-- Any orbit coset $\overline{C(h, m)}$ with $m > \ell(h)$ vanishes in $\Lambda_\Gamma(k)$. -/
lemma orbitElem_eq_zero_of_gt (Γ : BrauerConfiguration H) {h : H} (ht : ¬ Γ.IsTruncated (Γ.s h))
    {m : ℕ} (hm : Γ.specialCycleLength h < m) : Γ.orbitElem k h ht m = 0 :=
  (Γ.mkQBrauerAlgebra_eq_zero_iff k).mpr (Γ.ofPath_orbitTotalPath_mem_brauerIdeal_of_gt k ht hm)

/-- Special-cycle coset $\overline{C}_h = \pi_\Gamma(C_h) \in \Lambda_\Gamma(k)$. -/
noncomputable def specialCycleClass (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : Γ.BrauerAlgebra k :=
  Γ.mkQBrauerAlgebra k (Γ.specialCycleElem k h ht)

/-- Definitional unfolding of `BrauerConfiguration.specialCycleClass`. -/
lemma specialCycleClass_def (Γ : BrauerConfiguration H) (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.specialCycleClass k h ht = Γ.mkQBrauerAlgebra k (Γ.specialCycleElem k h ht) := rfl

/-- The $\ell(h)$-step orbit coset $\overline{C(h, \ell(h))}$ equals $\overline{C}_h$. -/
lemma orbitElem_specialCycleLength (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.orbitElem k h ht (Γ.specialCycleLength h) = Γ.specialCycleClass k h ht := rfl

/-- Type 1 relation in $\Lambda_\Gamma(k)$: co-polygonal non-truncated angles have equal
$\overline{C}_h$. -/
theorem specialCycleClass_eq_of_polygonOf_eq (Γ : BrauerConfiguration H) {h h' : H}
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (ht' : ¬ Γ.IsTruncated (Γ.s h'))
    (hp : Γ.polygonOf h = Γ.polygonOf h') :
    Γ.specialCycleClass k h ht = Γ.specialCycleClass k h' ht' :=
  sub_eq_zero.mp <| by
    rw [specialCycleClass_def, specialCycleClass_def, ← map_sub, mkQBrauerAlgebra_eq_zero_iff]
    exact Γ.type1RelElem_mem_brauerIdeal k ht ht' hp

/-- Left multiplication of any special-cycle coset $\overline{C}_h$ by any arrow coset
$\overline{\alpha}_{h'}$ vanishes in $\Lambda_\Gamma(k)$. -/
@[simp] lemma arrowElem_mul_specialCycleClass_eq_zero (Γ : BrauerConfiguration H) (h h' : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (ht' : ¬ Γ.IsTruncated (Γ.s h')) :
    Γ.arrowElem k h' ht' * Γ.specialCycleClass k h ht = 0 := by
  by_cases hp : Γ.polygonOf h = Γ.polygonOf h'
  · rw [Γ.specialCycleClass_eq_of_polygonOf_eq k ht ht' hp, arrowElem_def, specialCycleClass_def,
      ← map_mul, ← Γ.type2RelElem_eq_mul k h' ht', mkQBrauerAlgebra_eq_zero_iff]
    exact Γ.type2RelElem_mem_brauerIdeal k h' ht'
  · rw [arrowElem_def, specialCycleClass_def, ← map_mul, ofArrow_eq_ofPath, specialCycleElem_def,
      ofPath_mul_ofPath_of_not_composable, map_zero]
    rw [specialCycleTotalPath_snd_fst]; exact fun hq ↦ hp (Γ.qVertex_eq_iff_polygonOf_eq.mp hq)

/-- Right multiplication of any special-cycle coset $\overline{C}_h$ by any arrow coset
$\overline{\alpha}_{h'}$ vanishes in $\Lambda_\Gamma(k)$. -/
@[simp] lemma specialCycleClass_mul_arrowElem_eq_zero (Γ : BrauerConfiguration H) (h h' : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (ht' : ¬ Γ.IsTruncated (Γ.s h')) :
    Γ.specialCycleClass k h ht * Γ.arrowElem k h' ht' = 0 := by
  by_cases hp : Γ.polygonOf h = Γ.polygonOf (Γ.σ h')
  · rw [Γ.specialCycleClass_eq_of_polygonOf_eq k ht (Γ.not_isTruncated_σ ht') hp,
      specialCycleClass_def, arrowElem_def, ← map_mul,
      Γ.specialCycleElem_mul_ofArrow_eq_type2RelElem k h' ht', mkQBrauerAlgebra_eq_zero_iff]
    exact Γ.type2RelElem_mem_brauerIdeal k h' ht'
  · rw [specialCycleClass_def, arrowElem_def, ← map_mul, specialCycleElem_def, ofArrow_eq_ofPath,
      ofPath_mul_ofPath_of_not_composable, map_zero]
    exact fun hq ↦ hp (Γ.qVertex_eq_iff_polygonOf_eq.mp hq.symm)

/-- Any off-orbit product $\overline{\alpha}_{h'} \overline{\alpha}_h$ ($h' \neq \sigma(h)$)
vanishes in $\Lambda_\Gamma(k)$. -/
lemma arrowElem_mul_arrowElem_eq_zero_of_ne (Γ : BrauerConfiguration H) {h h' : H}
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (ht' : ¬ Γ.IsTruncated (Γ.s h')) (hne : h' ≠ Γ.σ h) :
    Γ.arrowElem k h' ht' * Γ.arrowElem k h ht = 0 := by
  by_cases hp : Γ.polygonOf (Γ.σ h) = Γ.polygonOf h'
  · let β : Γ.qVertex (Γ.σ h) ⟶ Γ.qVertex (Γ.σ h') :=
      ⟨h', ht', Γ.qVertex_eq_iff_polygonOf_eq.mpr hp.symm, rfl⟩
    have hβ : (ofArrow β : pathAlgebra k Γ.QuiverVertex) = ofArrow (Γ.arrowOfAngle h' ht') := by
      rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ← TotalPath.ofHom_def, ← TotalPath.ofHom_def,
        Γ.ofHom_eq_ofHom_arrowOfAngle β]
    rw [arrowElem_def, arrowElem_def, ← hβ, ← map_mul, ← Γ.type3RelElem_eq_mul k,
      mkQBrauerAlgebra_eq_zero_iff]
    exact Γ.type3RelElem_mem_brauerIdeal k (Γ.arrowOfAngle h ht) β hne
  · rw [arrowElem_def, arrowElem_def, ← map_mul, ofArrow_eq_ofPath, ofArrow_eq_ofPath,
      ofPath_mul_ofPath_of_not_composable, map_zero]
    exact fun hq ↦ hp (Γ.qVertex_eq_iff_polygonOf_eq.mp hq)
end BrauerIdealAndAlgebra

section AdmissibilityBound
variable {H : Type*} [Fintype H]

/-- Explicit admissibility bound $N_\Gamma = 2 + \max\{\ell(h) \mid h \in H\}$ on finite $H$. -/
noncomputable def admissibilityBound (Γ : BrauerConfiguration H) : ℕ :=
  2 + (Finset.univ.image Γ.specialCycleLength).max'
    ((@Finset.univ_nonempty H _ Γ.nonempty).image _)

/-- Definitional unfolding of `BrauerConfiguration.admissibilityBound`. -/
lemma admissibilityBound_def (Γ : BrauerConfiguration H) : Γ.admissibilityBound =
    2 + (Finset.univ.image Γ.specialCycleLength).max'
      ((@Finset.univ_nonempty H _ Γ.nonempty).image _) := rfl

/-- Identification of `BrauerConfiguration.admissibilityBound` with
$2 + \max(\{0\} \cup \{\ell(h) \mid h \in H\})$. -/
theorem admissibilityBound_eq_insert_zero (Γ : BrauerConfiguration H) :
    Γ.admissibilityBound = 2 + (insert 0 (Finset.univ.image Γ.specialCycleLength)).max'
      (Finset.insert_nonempty 0 _) := by
  rw [admissibilityBound_def, Finset.max'_insert 0 (Finset.univ.image Γ.specialCycleLength)
    ((@Finset.univ_nonempty H _ Γ.nonempty).image _), Nat.max_eq_right (Nat.zero_le _)]

/-- The admissibility bound $N_\Gamma$ is at least $2$. -/
lemma two_le_admissibilityBound (Γ : BrauerConfiguration H) : 2 ≤ Γ.admissibilityBound := by
  rw [admissibilityBound_def]; omega

/-- Every special cycle length $\ell(h)$ is strictly less than $N_\Gamma$. -/
lemma specialCycleLength_lt_admissibilityBound (Γ : BrauerConfiguration H) (h : H) :
    Γ.specialCycleLength h < Γ.admissibilityBound := by
  have hle := Finset.le_max' (Finset.univ.image Γ.specialCycleLength) _
    (Finset.mem_image_of_mem _ (Finset.mem_univ h))
  rw [admissibilityBound_def]; omega

/-- The polygon idempotents $\overline{e}_U$ ($U \in \Gamma_1$) sum to $1$ in
$\Lambda_\Gamma(k)$. -/
lemma sum_vertexIdem (k : Type*) [CommRing k] (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] :
    ∑ U : Γ.Polygon, Γ.vertexIdem k U = 1 := by
  rw [← (Γ.mkQBrauerAlgebra k).map_one, PathAlgebra.one_def, map_sum]
  exact Equiv.sum_comp (QuiverVertex.equivPolygon Γ).symm
    (fun v ↦ Γ.mkQBrauerAlgebra k (vertexIdempotent k v))

/-- Every path of length at least $N_\Gamma$ in $Q_\Gamma$ lies in $I_\Gamma$. -/
lemma ofPath_mem_brauerIdeal_of_admissibilityBound_le (k : Type*) [CommRing k]
    (Γ : BrauerConfiguration H) {w : TotalPath Γ.QuiverVertex}
    (hw : Γ.admissibilityBound ≤ w.2.2.length) : ofPath w ∈ Γ.brauerIdeal k := by
  have hpos : 0 < w.2.2.length := lt_of_lt_of_le (by positivity)
    (Γ.two_le_admissibilityBound.trans hw)
  rcases Γ.exists_orbitTotalPath_or_hasType3Factor_of_length_pos hpos with ⟨h, ht, horb⟩ | htype3
  · rw [horb]
    exact Γ.ofPath_orbitTotalPath_mem_brauerIdeal_of_gt k ht
      (lt_of_lt_of_le (Γ.specialCycleLength_lt_admissibilityBound h) hw)
  · exact Γ.ofPath_mem_brauerIdeal_of_hasType3Factor k htype3

/-- Unconditional lower admissibility inclusion $\mathfrak{R}^{N_\Gamma} \subseteq I_\Gamma$. -/
theorem arrowIdeal_pow_admissibilityBound_le_brauerIdeal (k : Type*) [CommRing k]
    (Γ : BrauerConfiguration H) :
    arrowIdeal k Γ.QuiverVertex ^ Γ.admissibilityBound ≤ Γ.brauerIdeal k := by
  intro f hf; rw [mem_arrowIdeal_pow, mem_pathSpan_iff] at hf
  suffices hsuff : f ∈ Submodule.restrictScalars k (Γ.brauerIdeal k) from hsuff
  rw [← (pathAlgebraBasis k Γ.QuiverVertex).linearCombination_repr f,
    Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ ?_
  simpa [coe_pathAlgebraBasis] using
    Γ.ofPath_mem_brauerIdeal_of_admissibilityBound_le k (hf x (Finsupp.mem_support_iff.mp hx))
end AdmissibilityBound

section AdmissibilityAndRadical
variable {H : Type*} [Finite H]

section CommRing
variable (k : Type*) [CommRing k]

/-- Upper admissibility inclusion $I_\Gamma \subseteq \mathfrak{R}^2$ for $I_\Gamma$. -/
theorem brauerIdeal_le_arrowIdeal_sq (Γ : BrauerConfiguration H) :
    Γ.brauerIdeal k ≤ arrowIdeal k Γ.QuiverVertex ^ 2 := by
  have hpath : ∀ y : TotalPath Γ.QuiverVertex, 2 ≤ y.2.2.length →
      (ofPath y : pathAlgebra k Γ.QuiverVertex) ∈ arrowIdeal k Γ.QuiverVertex ^ 2 :=
    fun y hy ↦ Ideal.pow_le_pow_right hy (ofPath_mem_arrowIdeal_pow y)
  rw [← Ideal.asIdeal_toTwoSided (arrowIdeal k Γ.QuiverVertex ^ 2)]
  refine TwoSidedIdeal.asIdeal.monotone (TwoSidedIdeal.span_le.mpr fun x hx ↦ ?_)
  rw [SetLike.mem_coe, Ideal.mem_toTwoSided]
  rcases hx with (⟨h, h', ht, ht', -, rfl⟩ | ⟨h, ht, rfl⟩) | ⟨u, m, v, α, β, -, rfl⟩
  · exact sub_mem (hpath _ ((Γ.length_specialCycleTotalPath h ht).symm ▸
        (Γ.two_le_specialCycleLength_iff_not_isTruncated h).mpr ht))
      (hpath _ ((Γ.length_specialCycleTotalPath h' ht').symm ▸
        (Γ.two_le_specialCycleLength_iff_not_isTruncated h').mpr ht'))
  · have hlen := (Γ.two_le_specialCycleLength_iff_not_isTruncated h).mpr ht
    exact hpath _ (by simp only [length_specialCycleArrowTotalPath]; omega)
  · exact hpath _ (by simp)

/-- **Admissibility of the pruned Brauer ideal**: on any finite angle type $H$ (and in particular
when $\Gamma$ is nondegenerate), $I_\Gamma$ is admissible (`TauCeti.IsAdmissibleIdeal`). -/
theorem isAdmissibleIdeal_brauerIdeal (Γ : BrauerConfiguration H) :
    IsAdmissibleIdeal (Γ.brauerIdeal k) where
  exists_arrowIdeal_pow_le := by
    cases nonempty_fintype H
    exact ⟨Γ.admissibilityBound, Γ.arrowIdeal_pow_admissibilityBound_le_brauerIdeal k⟩
  le_arrowIdeal_sq := Γ.brauerIdeal_le_arrowIdeal_sq k

/-- Unconditionally on any finite angle type $H$, $\Lambda_\Gamma(k)$ is a finitely generated
$k$-module. -/
instance instModuleFiniteBrauerAlgebra (Γ : BrauerConfiguration H) :
    Module.Finite k (Γ.BrauerAlgebra k) := by
  cases nonempty_fintype H
  set π : pathAlgebra k Γ.QuiverVertex →ₗ[k] Γ.BrauerAlgebra k :=
    (Γ.mkQBrauerAlgebra k).toLinearMap with hπ
  have htop : Submodule.span k
      (Set.range fun x : TotalPath Γ.QuiverVertex ↦ π (ofPath x)) = ⊤ := by
    have hmap : Submodule.map π ⊤ = ⊤ := by
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr (fun y ↦ by
        obtain ⟨f, rfl⟩ := Γ.mkQBrauerAlgebra_surjective k y; exact ⟨f, rfl⟩)]
    rw [← hmap, ← (pathAlgebraBasis k Γ.QuiverVertex).span_eq, Submodule.map_span,
      coe_pathAlgebraBasis, ← Set.range_comp]; rfl
  have hshort : Submodule.span k ((fun x : TotalPath Γ.QuiverVertex ↦ π (ofPath x)) ''
      {x | x.2.2.length < Γ.admissibilityBound}) = ⊤ := by
    refine le_antisymm le_top ?_; rw [← htop]
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x ↦ SetLike.mem_coe.mpr ?_)
    by_cases hx : x.2.2.length < Γ.admissibilityBound
    · exact Submodule.subset_span ⟨x, hx, rfl⟩
    · have hzero : π (ofPath x) = 0 := by
        rw [hπ, AlgHom.toLinearMap_apply, mkQBrauerAlgebra_eq_zero_iff]
        exact Γ.ofPath_mem_brauerIdeal_of_admissibilityBound_le k (by omega)
      rw [hzero]; exact Submodule.zero_mem _
  exact ⟨hshort ▸ Submodule.fg_span ((finite_setOf_length_lt Γ.admissibilityBound).image _)⟩

/-- Over a nontrivial commutative ring $k$, $\Lambda_\Gamma(k)$ is nontrivial. -/
instance instNontrivialBrauerAlgebra [Nontrivial k] (Γ : BrauerConfiguration H) :
    Nontrivial (Γ.BrauerAlgebra k) := (Γ.isAdmissibleIdeal_brauerIdeal k).nontrivial_quotient

/-- Over a nontrivial commutative ring $k$, every polygon idempotent $\overline{e}_U$ is nonzero
in $\Lambda_\Gamma(k)$. -/
lemma vertexIdem_ne_zero [Nontrivial k] (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.vertexIdem k U ≠ 0 := by
  rw [vertexIdem_def, ne_eq, mkQBrauerAlgebra_eq_zero_iff]
  exact (Γ.isAdmissibleIdeal_brauerIdeal k).vertexIdempotent_notMem ⟨U⟩

/-- Over a nontrivial commutative ring $k$, every pruned arrow coset $\overline{\alpha}_h$ is
nonzero in $\Lambda_\Gamma(k)$. -/
lemma arrowElem_ne_zero [Nontrivial k] (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : Γ.arrowElem k h ht ≠ 0 := by
  rw [arrowElem_def, ne_eq, mkQBrauerAlgebra_eq_zero_iff]
  exact (Γ.isAdmissibleIdeal_brauerIdeal k).ofArrow_notMem (Γ.arrowOfAngle h ht)
end CommRing

section Field
variable (K : Type*) [Field K]
/-- Over any field $K$ and finite angle type $H$, $\Lambda_\Gamma(K)$ is finite-dimensional. -/
instance instFiniteDimensionalBrauerAlgebra (Γ : BrauerConfiguration H) :
    FiniteDimensional K (Γ.BrauerAlgebra K) :=
  (Γ.isAdmissibleIdeal_brauerIdeal K).finiteDimensional_quotient

/-- Over any field $K$ and finite $H$, $\Lambda_\Gamma(K)$ is basic (`TauCeti.IsBasic`). -/
theorem isBasic_brauerAlgebra (Γ : BrauerConfiguration H) : IsBasic (Γ.BrauerAlgebra K) :=
  (Γ.isAdmissibleIdeal_brauerIdeal K).isBasic

/-- Over any field $K$ and finite $H$, $J(\Lambda_\Gamma(K)) = \pi_\Gamma(\mathfrak{R})$. -/
theorem jacobson_brauerAlgebra_eq_map_arrowIdeal (Γ : BrauerConfiguration H) :
    Ring.jacobson (Γ.BrauerAlgebra K) =
      (arrowIdeal K Γ.QuiverVertex).map (Ideal.Quotient.mk (Γ.brauerIdeal K)) :=
  (Γ.isAdmissibleIdeal_brauerIdeal K).jacobson_eq_map_arrowIdeal

/-- Canonical $K$-algebra isomorphism $\Lambda_\Gamma(K) / J(\Lambda_\Gamma(K)) \simeq_K
(\Gamma.\mathrm{Polygon} \to K)$ induced by reading off stationary-idempotent coordinates. -/
noncomputable def quotientJacobsonBrauerAlgEquiv (Γ : BrauerConfiguration H) :
    (Γ.BrauerAlgebra K ⧸ Ring.jacobson (Γ.BrauerAlgebra K)) ≃ₐ[K] (Γ.Polygon → K) :=
  (Γ.isAdmissibleIdeal_brauerIdeal K).quotientJacobsonAlgEquiv.trans
    (AlgEquiv.piCongrLeft' K (fun _ : Γ.QuiverVertex ↦ K) (QuiverVertex.equivPolygon Γ))

/-- Definitional unfolding of `BrauerConfiguration.quotientJacobsonBrauerAlgEquiv`. -/
lemma quotientJacobsonBrauerAlgEquiv_def (Γ : BrauerConfiguration H) :
    Γ.quotientJacobsonBrauerAlgEquiv K =
      (Γ.isAdmissibleIdeal_brauerIdeal K).quotientJacobsonAlgEquiv.trans
        (AlgEquiv.piCongrLeft' K (fun _ : Γ.QuiverVertex ↦ K) (QuiverVertex.equivPolygon Γ)) := rfl

/-- Evaluation of `BrauerConfiguration.quotientJacobsonBrauerAlgEquiv` on the radical coset of
$\pi_\Gamma(f)$ extracts the stationary-path coordinate of $f$ at $U$. -/
@[simp] lemma quotientJacobsonBrauerAlgEquiv_mk_mkQ (Γ : BrauerConfiguration H)
    (f : pathAlgebra K Γ.QuiverVertex) (U : Γ.Polygon) :
    Γ.quotientJacobsonBrauerAlgEquiv K
        (Ideal.Quotient.mk (Ring.jacobson (Γ.BrauerAlgebra K)) (Γ.mkQBrauerAlgebra K f)) U =
      (pathAlgebraBasis K Γ.QuiverVertex).repr f ⟨⟨U⟩, ⟨U⟩, Quiver.Path.nil⟩ := by
  simp [quotientJacobsonBrauerAlgEquiv, mkQBrauerAlgebra_eq_mk, AlgEquiv.piCongrLeft'_apply,
    Equiv.piCongrLeft'_apply]

/-- Evaluation of `BrauerConfiguration.quotientJacobsonBrauerAlgEquiv` on $\overline{e}_U$ produces
the indicator `Pi.single U 1`. -/
theorem quotientJacobsonBrauerAlgEquiv_mk_vertexIdem (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] (U : Γ.Polygon) :
    Γ.quotientJacobsonBrauerAlgEquiv K
        (Ideal.Quotient.mk (Ring.jacobson (Γ.BrauerAlgebra K)) (Γ.vertexIdem K U)) =
      Pi.single U (1 : K) := by
  ext V
  have heval : Γ.quotientJacobsonBrauerAlgEquiv K
      (Ideal.Quotient.mk (Ring.jacobson (Γ.BrauerAlgebra K)) (Γ.vertexIdem K U)) V =
        trivialCoeff K Γ.QuiverVertex (vertexIdempotent K ⟨U⟩) ⟨V⟩ := by
    rw [vertexIdem_def, quotientJacobsonBrauerAlgEquiv_mk_mkQ, trivialCoeff_apply]
  rw [heval, trivialCoeff_vertexIdempotent]
  by_cases hUV : U = V
  · subst hUV; simp
  · rw [Pi.single_eq_of_ne (fun h ↦ hUV (congrArg QuiverVertex.polygon h.symm)),
      Pi.single_eq_of_ne (Ne.symm hUV)]
end Field
end AdmissibilityAndRadical

section Witnesses
/-- Concrete non-vacuity witness on `H = Fin 4`: two $2$-gons $\{0, 2\}$ and $\{1, 3\}$ with
$2$-cycles $\sigma = (0\;1)(2\;3)$ and $\mathfrak{m} \equiv 1$ admit an off-orbit two-arrow path in
`BrauerConfiguration.HasType3Factor` while stationary/orbit paths satisfy
`¬ BrauerConfiguration.HasType3Factor`. -/
theorem exists_hasType3Factor_and_exists_not_hasType3Factor :
    ∃ (Γ : BrauerConfiguration (Fin 4)),
      (∃ w : TotalPath Γ.QuiverVertex, Γ.HasType3Factor w) ∧
      (∃ w : TotalPath Γ.QuiverVertex, ¬ Γ.HasType3Factor w) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let ψ : Setoid (Fin 4) := Setoid.ker (fun x : Fin 4 ↦ x.val % 2)
  let Γ : BrauerConfiguration (Fin 4) :=
    ⟨σ, ψ, fun _ ↦ 1, ⟨0⟩, fun _ ↦ Nat.zero_lt_one, fun x ↦
      ⟨x + 2, by fin_cases x <;> decide,
        by change x.val % 2 = (x + 2).val % 2; fin_cases x <;> decide⟩⟩
  have hσ0 : Γ.σ 0 = 1 := by decide
  have hnt0 : ¬ Γ.IsTruncated (Γ.s 0) := Γ.not_isTruncated_of_apply_ne (by rw [hσ0]; decide)
  have hnt3 : ¬ Γ.IsTruncated (Γ.s 3) :=
    Γ.not_isTruncated_of_apply_ne (by change σ 3 ≠ 3; decide)
  have hq : Γ.qVertex (Γ.σ 0) = Γ.qVertex 3 := by
    rw [hσ0, Γ.qVertex_eq_iff]; change (1 : Fin 4).val % 2 = (3 : Fin 4).val % 2; decide
  let α : Γ.qVertex 0 ⟶ Γ.qVertex (Γ.σ 0) := Γ.arrowOfAngle 0 hnt0
  let β : Γ.qVertex (Γ.σ 0) ⟶ Γ.qVertex (Γ.σ 3) := ⟨3, hnt3, hq.symm, rfl⟩
  have hne : β.angle ≠ Γ.σ α.angle := by change (3 : Fin 4) ≠ Γ.σ 0; rw [hσ0]; decide
  exact ⟨Γ, ⟨_, Γ.hasType3Factor_type3 α β hne⟩,
    ⟨Γ.orbitTotalPath 0 hnt0 1, Γ.not_hasType3Factor_orbitTotalPath 0 hnt0 1⟩⟩
end Witnesses
end BrauerConfiguration
