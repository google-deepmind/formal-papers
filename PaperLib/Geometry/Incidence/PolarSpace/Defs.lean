module

public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic
public import Mathlib.Order.ModularLattice

/-!
# Polar Spaces, Singular Subspaces, and Veblen–Young Incidence

Foundational incidence theory for non-degenerate, thick-lined polar spaces
(`Configuration.IsPolarSpace`) on `(P, L)` with `[Membership P L]`, embedding thick generalized
quadrangles (`Configuration.IsGeneralizedQuadrangle`), developing subspaces (`PolarSpace.Subspace`),
singular subspaces (`PolarSpace.SingularSubspace`), perpendicularity and projection subspaces
$X^Y = \langle X, Y \cap X^\perp \rangle$ (`PolarSpace.SingularSubspace.projSubspace`), singular
Veblen–Young projectivity (`PolarSpace.HasSingularVeblenYoung`), and the Dedekind modular lattice
of singular subspaces inside a fixed singular subspace (`PolarSpace.SingularSubspace.Sub`).

## Main declarations

- `Configuration.IsPolarSpace`: Buekenhout–Shult axioms for non-degenerate thick-lined polar
  spaces, extending `Configuration.PartialLinear`.
- `Configuration.IsGeneralizedQuadrangle.toIsPolarSpace`,
  `Configuration.IsPolarSpace.perp_subset_perp_iff`: embedding of thick generalized quadrangles
  and radical-triviality $a^\perp \subseteq p^\perp \iff a = p$.
- `PolarSpace.IsSubspace`, `PolarSpace.Subspace`, `PolarSpace.span`,
  `PolarSpace.isSubspace_setPerp`: subspace closure, complete lattice `PolarSpace.Subspace P L`,
  and orthogonal complements.
- `PolarSpace.IsSingular`, `PolarSpace.SingularSubspace`, `PolarSpace.SingularSubspace.IsPerp`,
  `PolarSpace.SingularSubspace.supOfIsPerp`, `PolarSpace.SingularSubspace.projSubspace`:
  singular subspaces, collinearity of singular subspaces, and projective joins $X^Y$.
- `PolarSpace.HasSingularVeblenYoung`, `PolarSpace.SingularSubspace.mem_supOfIsPerp_iff`,
  `PolarSpace.SingularSubspace.Sub`: Veblen–Young incidence inside singular subspaces, interval
  joins $X \sqcup Y$, and Dedekind modularity on sub-intervals $[ \bot, M ]$.

## References

* Antonio Pasini, *Computations regarding certain graphs associated to finite polar spaces*,
  arXiv:2105.12616 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Configuration

section PolarSpaceAxioms

/-- A point-line configuration `(P, L)` is a non-degenerate thick-lined *polar space*
(Buekenhout–Shult axioms) if it is partial linear, has nonempty points, every line contains at
least three pairwise distinct points, every point lies on at least one line, every point-line pair
`(p, l)` satisfies the one-or-all collinearity axiom, and no point is collinear with all points. -/
class IsPolarSpace (P L : Type*) [Membership P L] : Prop extends PartialLinear P L where
  /-- There exists at least one point. -/
  nonempty_points : Nonempty P
  /-- Every line contains at least three pairwise distinct points. -/
  three_le_pointsOn : ∀ l : L, ∃ p₁ p₂ p₃ : P,
    p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃
  /-- Every point lies on at least one line. -/
  one_le_linesThrough : ∀ p : P, ∃ l : L, p ∈ l
  /-- Buekenhout–Shult one-or-all collinearity axiom. -/
  collinear_or_existsUnique : ∀ (p : P) (l : L),
    (∀ q ∈ l, Collinear L p q) ∨ ∃! q : P, q ∈ l ∧ Collinear L p q
  /-- Non-degeneracy: no point is collinear with every point. -/
  not_collinear_univ : ∀ p : P, ∃ q : P, ¬ Collinear L p q

variable {P L : Type*} [Membership P L]

/-- Explicit characterization of `Configuration.IsPolarSpace`. -/
lemma isPolarSpace_iff :
    IsPolarSpace P L ↔ PartialLinear P L ∧ Nonempty P ∧
      (∀ l : L, ∃ p₁ p₂ p₃ : P, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
      (∀ p : P, ∃ l : L, p ∈ l) ∧
      (∀ (p : P) (l : L), (∀ q ∈ l, Collinear L p q) ∨ ∃! q : P, q ∈ l ∧ Collinear L p q) ∧
      (∀ p : P, ∃ q : P, ¬ Collinear L p q) :=
  ⟨fun h ↦ ⟨h.toPartialLinear, h.nonempty_points, h.three_le_pointsOn, h.one_le_linesThrough,
     h.collinear_or_existsUnique, h.not_collinear_univ⟩,
   fun ⟨_, hne, hpts, hlns, hoa, hnd⟩ ↦ ⟨hne, hpts, hlns, hoa, hnd⟩⟩

namespace IsPolarSpace

section Basic

/-- The line carrier of a polar space is nonempty. -/
theorem nonempty_lines [hPS : IsPolarSpace P L] : Nonempty L :=
  let ⟨p⟩ := hPS.nonempty_points
  let ⟨l, _⟩ := hPS.one_le_linesThrough p
  ⟨l⟩

/-- The point carrier of a polar space is nontrivial. -/
theorem nontrivial_points [hPS : IsPolarSpace P L] : Nontrivial P :=
  let ⟨l⟩ := nonempty_lines (P := P) (L := L)
  let ⟨p₁, p₂, _, _, _, _, hne, _⟩ := hPS.three_le_pointsOn l
  ⟨⟨p₁, p₂, hne⟩⟩

/-- The line carrier of a polar space is nontrivial. -/
theorem nontrivial_lines [hPS : IsPolarSpace P L] : Nontrivial L := by
  obtain ⟨p⟩ := hPS.nonempty_points
  obtain ⟨l₁, hpl₁⟩ := hPS.one_le_linesThrough p
  obtain ⟨q, hnq⟩ := hPS.not_collinear_univ p
  obtain ⟨l₂, hql₂⟩ := hPS.one_le_linesThrough q
  exact ⟨⟨l₁, l₂, fun h ↦ hnq ⟨l₁, hpl₁, h ▸ hql₂⟩⟩⟩

variable [hPS : IsPolarSpace P L]

/-- Every point in a polar space is collinear with itself. -/
theorem collinear_refl (p : P) : Collinear L p p :=
  let ⟨l, hpl⟩ := hPS.one_le_linesThrough p
  ⟨l, hpl, hpl⟩

/-- Every point lies in its own perpendicular neighborhood. -/
theorem self_mem_perp (p : P) : p ∈ perp L p :=
  collinear_refl p

/-- Every polar space is a `Configuration.Nondegenerate` configuration. -/
theorem nondegenerate : Nondegenerate P L where
  exists_point l := by
    obtain ⟨p₁, _, _, hp₁l, _⟩ := hPS.three_le_pointsOn l
    obtain ⟨x, hx⟩ := hPS.not_collinear_univ p₁
    exact ⟨x, fun hxl ↦ hx ⟨l, hp₁l, hxl⟩⟩
  exists_line p := by
    obtain ⟨q, hnq⟩ := hPS.not_collinear_univ p
    obtain ⟨l, hql⟩ := hPS.one_le_linesThrough q
    exact ⟨l, fun hpl ↦ hnq ⟨l, hpl, hql⟩⟩
  eq_or_eq := PartialLinear.eq_or_eq

/-- If `q` is collinear with two distinct points of a line `l`, then `q` is collinear with every
point on `l`. -/
theorem mem_of_collinear_two {p₁ p₂ q : P} {l : L} (hp : p₁ ≠ p₂) (h₁ : p₁ ∈ l) (h₂ : p₂ ∈ l)
    (hq₁ : Collinear L q p₁) (hq₂ : Collinear L q p₂) : ∀ r ∈ l, Collinear L q r := by
  rcases hPS.collinear_or_existsUnique q l with hall | ⟨u, _, huniq⟩
  · exact hall
  · exfalso
    exact hp ((huniq p₁ ⟨h₁, hq₁⟩).trans (huniq p₂ ⟨h₂, hq₂⟩).symm)

/-- A third point on any line `l` distinct from two given points `p` and `q`. -/
theorem exists_ne_two_points_on (l : L) (p q : P) :
    ∃ r : P, r ∈ l ∧ r ≠ p ∧ r ≠ q := by
  classical
  rcases hPS.three_le_pointsOn l with ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩
  by_cases hp₁ : p₁ = p
  · exact if hq₂ : p₂ = q then
      ⟨p₃, h₃, fun h ↦ h₁₃ (hp₁.trans h.symm), fun h ↦ h₂₃ (hq₂.trans h.symm)⟩
    else ⟨p₂, h₂, fun h ↦ h₁₂ (hp₁.trans h.symm), hq₂⟩
  · by_cases hq₁ : p₁ = q
    · exact if hp₂ : p₂ = p then
        ⟨p₃, h₃, fun h ↦ h₂₃ (hp₂.trans h.symm), fun h ↦ h₁₃ (hq₁.trans h.symm)⟩
      else ⟨p₂, h₂, hp₂, fun h ↦ h₁₂ (hq₁.trans h.symm)⟩
    · exact ⟨p₁, h₁, hp₁, hq₁⟩

/-- Unique line joining two distinct collinear points `p ≠ q` in a polar space. -/
noncomputable def lineThrough {p q : P} (_ : p ≠ q) (hcol : Collinear L p q) : L :=
  hcol.choose

omit hPS in
/-- The first endpoint lies on `lineThrough hpq hcol`. -/
@[simp] theorem mem_left_lineThrough {p q : P} (hpq : p ≠ q) (hcol : Collinear L p q) :
    p ∈ lineThrough hpq hcol :=
  hcol.choose_spec.1

omit hPS in
/-- The second endpoint lies on `lineThrough hpq hcol`. -/
@[simp] theorem mem_right_lineThrough {p q : P} (hpq : p ≠ q) (hcol : Collinear L p q) :
    q ∈ lineThrough hpq hcol :=
  hcol.choose_spec.2

/-- Any line containing two distinct points equals `lineThrough`. -/
theorem lineThrough_unique {p q : P} (hpq : p ≠ q) (hcol : Collinear L p q) {l : L}
    (hp : p ∈ l) (hq : q ∈ l) : l = lineThrough hpq hcol :=
  PartialLinear.eq_of_ne_point hpq hp hq (mem_left_lineThrough hpq hcol)
    (mem_right_lineThrough hpq hcol)

/-- **Radical triviality**: in any polar space, `perp L a ⊆ perp L p` implies `a = p`. -/
theorem perp_subset_perp_iff {a p : P} : perp L a ⊆ perp L p ↔ a = p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Set.Subset.rfl⟩
  by_contra hap
  have hcol_ap : Collinear L a p := (mem_perp_iff.mp (h (self_mem_perp a))).symm
  obtain ⟨l, hal, hpl⟩ := hcol_ap
  have hfact : ∀ y ∈ perp L a, ∀ w ∈ l, Collinear L y w := fun y hy w hw ↦
    mem_of_collinear_two hap hal hpl (mem_perp_iff.mp hy).symm (mem_perp_iff.mp (h hy)).symm w hw
  obtain ⟨x, hnx⟩ := hPS.not_collinear_univ p
  have hx_l : ∃! q : P, q ∈ l ∧ Collinear L x q :=
    (hPS.collinear_or_existsUnique x l).resolve_left fun hall ↦ hnx (hall p hpl).symm
  obtain ⟨q, ⟨hql, hxq⟩, hq_uniq⟩ := hx_l
  obtain ⟨z, hnz⟩ := hPS.not_collinear_univ q
  have hz_l : ∃! r : P, r ∈ l ∧ Collinear L z r :=
    (hPS.collinear_or_existsUnique z l).resolve_left fun hall ↦ hnz (hall q hql).symm
  obtain ⟨r, ⟨hrl, hzr⟩, -⟩ := hz_l
  have hrq : r ≠ q := fun hr ↦ hnz (hr ▸ hzr.symm)
  have hzr_ne : z ≠ r := fun hz ↦ hnz (hz ▸ ⟨l, hql, hrl⟩)
  let n : L := lineThrough hzr_ne hzr
  have hzn : z ∈ n := mem_left_lineThrough hzr_ne hzr
  have hrn : r ∈ n := mem_right_lineThrough hzr_ne hzr
  have hnxr : ¬ Collinear L x r := fun hxr ↦ hrq (hq_uniq r ⟨hrl, hxr⟩)
  have hx_n : ∃! s : P, s ∈ n ∧ Collinear L x s :=
    (hPS.collinear_or_existsUnique x n).resolve_left fun hall ↦ hnxr (hall r hrn)
  obtain ⟨s, ⟨hsn, hxs⟩, -⟩ := hx_n
  have hsr : s ≠ r := fun hs ↦ hnxr (hs ▸ hxs)
  have hxs_ne : x ≠ s := fun hx ↦ hnxr ⟨n, hx ▸ hsn, hrn⟩
  let k : L := lineThrough hxs_ne hxs
  have hxk : x ∈ k := mem_left_lineThrough hxs_ne hxs
  have hsk : s ∈ k := mem_right_lineThrough hxs_ne hxs
  have hau : ∃ u ∈ k, Collinear L a u := by
    rcases hPS.collinear_or_existsUnique a k with hall | ⟨u, hu, -⟩
    · exact ⟨x, hxk, hall x hxk⟩
    · exact ⟨u, hu.1, hu.2⟩
  obtain ⟨u, huk, hau⟩ := hau
  have hu_ne_x : u ≠ x := fun hu ↦ hnx (mem_perp_iff.mp (h (mem_perp_iff.mpr (hu ▸ hau))))
  have hqu : Collinear L q u := (hfact u (mem_perp_iff.mpr hau) q hql).symm
  have hqs : Collinear L q s :=
    mem_of_collinear_two hu_ne_x huk hxk hqu hxq.symm s hsk
  have hqr : Collinear L q r := ⟨l, hql, hrl⟩
  exact hnz (mem_of_collinear_two hsr.symm hrn hsn hqr hqs z hzn)

/-- The perpendicular-neighborhood map `perp L : P → Set P` is injective in any polar space. -/
theorem perp_injective : Function.Injective (perp L) := fun _ _ h ↦
  perp_subset_perp_iff.mp h.subset

/-- Double orthogonal complement of a point equals the singleton `{p}`. -/
@[simp, grind =] theorem setPerp_perp_eq (p : P) : setPerp L (perp L p) = {p} := by
  ext a
  rw [mem_setPerp_iff, Set.mem_singleton_iff]
  exact ⟨fun ha ↦ (perp_subset_perp_iff.mp fun y hy ↦ mem_perp_iff.mpr (ha y hy).symm).symm,
    fun ha _ hy ↦ ha ▸ (mem_perp_iff.mp hy).symm⟩

end Basic

/-- Transport `Configuration.IsPolarSpace` across an incidence isomorphism. -/
theorem iso [hPS : IsPolarSpace P L] {P₂ L₂ : Type*} [Membership P₂ L₂]
    (e : Iso P L P₂ L₂) : IsPolarSpace P₂ L₂ where
  toPartialLinear := e.partialLinear
  nonempty_points := ⟨e.pointEquiv hPS.nonempty_points.some⟩
  three_le_pointsOn l := by
    obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
      hPS.three_le_pointsOn (e.lineEquiv.symm l)
    exact ⟨e.pointEquiv p₁, e.pointEquiv p₂, e.pointEquiv p₃,
      e.pointEquiv_mem_iff.mpr h₁, e.pointEquiv_mem_iff.mpr h₂, e.pointEquiv_mem_iff.mpr h₃,
      e.pointEquiv.injective.ne h₁₂, e.pointEquiv.injective.ne h₁₃, e.pointEquiv.injective.ne h₂₃⟩
  one_le_linesThrough p := by
    obtain ⟨l, hpl⟩ := hPS.one_le_linesThrough (e.pointEquiv.symm p)
    exact ⟨e.lineEquiv l, e.mem_lineEquiv_iff.mpr hpl⟩
  collinear_or_existsUnique p l := by
    have hcol_iff : ∀ (x y : P), Collinear L₂ (e.pointEquiv x) (e.pointEquiv y) ↔
        Collinear L x y := by
      intro x y
      refine ⟨fun ⟨m, hx, hy⟩ ↦ ⟨e.lineEquiv.symm m, e.pointEquiv_mem_iff.mp hx,
          e.pointEquiv_mem_iff.mp hy⟩,
        fun ⟨m, hx, hy⟩ ↦ ⟨e.lineEquiv m, e.mem_iff.mpr hx, e.mem_iff.mpr hy⟩⟩
    rcases hPS.collinear_or_existsUnique (e.pointEquiv.symm p) (e.lineEquiv.symm l) with
      hall | ⟨q, ⟨hql, hcol⟩, huniq⟩
    · refine Or.inl fun r hr ↦ ?_
      have h := hall (e.pointEquiv.symm r) (e.pointEquiv_mem_iff.mp (by simpa using hr))
      have h2 := (hcol_iff (e.pointEquiv.symm p) (e.pointEquiv.symm r)).mpr h
      simpa using h2
    · refine Or.inr ⟨e.pointEquiv q, ⟨e.pointEquiv_mem_iff.mpr hql, ?_⟩, fun r ⟨hrl, hrcol⟩ ↦ ?_⟩
      · have h2 := (hcol_iff (e.pointEquiv.symm p) q).mpr hcol
        simpa using h2
      · have hrcol' : Collinear L (e.pointEquiv.symm p) (e.pointEquiv.symm r) :=
          (hcol_iff _ _).mp (by simpa using hrcol)
        exact e.pointEquiv.apply_symm_apply r ▸
          congrArg e.pointEquiv (huniq _ ⟨e.pointEquiv_mem_iff.mp (by simpa using hrl), hrcol'⟩)
  not_collinear_univ p := by
    obtain ⟨q, hnq⟩ := hPS.not_collinear_univ (e.pointEquiv.symm p)
    refine ⟨e.pointEquiv q, fun ⟨m, hpm, hqm⟩ ↦ hnq ⟨e.lineEquiv.symm m, ?_, ?_⟩⟩
    · exact e.pointEquiv_mem_iff.mp (by simpa using hpm)
    · exact e.pointEquiv_mem_iff.mp hqm

/-- Being a polar space is invariant under incidence isomorphism. -/
theorem iso_iff {P₂ L₂ : Type*} [Membership P₂ L₂] (e : Iso P L P₂ L₂) :
    IsPolarSpace P L ↔ IsPolarSpace P₂ L₂ :=
  ⟨fun _ ↦ iso e, fun _ ↦ iso e.symm⟩

end IsPolarSpace

/-- Every thick generalized quadrangle `Configuration.IsGeneralizedQuadrangle` is a polar space
`Configuration.IsPolarSpace`. -/
theorem IsGeneralizedQuadrangle.toIsPolarSpace [hQ : IsGeneralizedQuadrangle P L] :
    IsPolarSpace P L where
  toPartialLinear := hQ.toPartialLinear
  nonempty_points := hQ.nonempty_points
  three_le_pointsOn := hQ.three_le_pointsOn
  one_le_linesThrough p := let ⟨l, _, _, hpl, _⟩ := hQ.three_le_linesThrough p; ⟨l, hpl⟩
  collinear_or_existsUnique p l := by
    by_cases hpl : p ∈ l
    · exact Or.inl fun q hql ↦ ⟨l, hpl, hql⟩
    · exact Or.inr (hQ.existsUnique_proj hpl)
  not_collinear_univ p := by
    classical
    rcases hQ.three_le_linesThrough p with ⟨l₁, _, _, hpl₁, _⟩
    rcases hQ.three_le_pointsOn l₁ with ⟨p₁, p₂, _, hp₁, hp₂, _, hp₁₂, _⟩
    obtain ⟨r, hrl₁, hrp⟩ : ∃ r : P, r ∈ l₁ ∧ r ≠ p :=
      if h : p₁ = p then ⟨p₂, hp₂, fun h' ↦ hp₁₂ (h.trans h'.symm)⟩ else ⟨p₁, hp₁, h⟩
    rcases hQ.three_le_linesThrough r with ⟨m₁, m₂, _, hrm₁, hrm₂, _, hm₁₂, _⟩
    obtain ⟨m, hml, hrm⟩ : ∃ m : L, m ≠ l₁ ∧ r ∈ m :=
      if h : m₁ = l₁ then ⟨m₂, fun h' ↦ hm₁₂ (h.trans h'.symm), hrm₂⟩ else ⟨m₁, h, hrm₁⟩
    rcases hQ.three_le_pointsOn m with ⟨q₁, q₂, _, hq₁, hq₂, _, hq₁₂, _⟩
    obtain ⟨q, hqm, hqr⟩ : ∃ q : P, q ∈ m ∧ q ≠ r :=
      if h : q₁ = r then ⟨q₂, hq₂, fun h' ↦ hq₁₂ (h.trans h'.symm)⟩ else ⟨q₁, hq₁, h⟩
    have hqp : q ≠ p := fun h ↦
      hml (PartialLinear.eq_of_ne_point hqr hqm hrm (h ▸ hpl₁) hrl₁)
    refine ⟨q, fun ⟨k, hpk, hqk⟩ ↦ ?_⟩
    have hkl₁ : k ≠ l₁ := fun h ↦ hml (PartialLinear.eq_of_ne_point hqr hqm hrm (h ▸ hqk) hrl₁)
    have hkm : k ≠ m := fun h ↦ hml (PartialLinear.eq_of_ne_point hrp.symm (h ▸ hpk) hrm hpl₁ hrl₁)
    exact hQ.hasNoTriangles p r q l₁ m k hrp.symm hqp.symm hqr.symm hml.symm hkl₁.symm hkm.symm
      hpl₁ hrl₁ hrm hqm hqk hpk

end PolarSpaceAxioms

end Configuration

namespace PolarSpace

open Configuration

section SubspaceAndSingular

/-- A set `S : Set P` is a *subspace* of `(P, L)` if any line meeting `S` in two distinct points is
wholly contained in `S`. -/
def IsSubspace {P : Type*} (L : Type*) [Membership P L] (S : Set P) : Prop :=
  ∀ ⦃p q : P⦄ ⦃l : L⦄, p ≠ q → p ∈ S → q ∈ S → p ∈ l → q ∈ l → ∀ r ∈ l, r ∈ S

section

variable {P L : Type*} [Membership P L]

/-- Explicit characterization of `PolarSpace.IsSubspace`. -/
theorem isSubspace_iff {S : Set P} :
    IsSubspace L S ↔
      ∀ ⦃p q : P⦄ ⦃l : L⦄, p ≠ q → p ∈ S → q ∈ S → p ∈ l → q ∈ l → ∀ r ∈ l, r ∈ S :=
  Iff.rfl

/-- The empty set is a subspace. -/
theorem isSubspace_empty : IsSubspace L (∅ : Set P) := fun _ _ _ _ hp _ ↦ hp.elim

/-- The whole point set `Set.univ` is a subspace. -/
theorem isSubspace_univ : IsSubspace L (Set.univ : Set P) := fun _ _ _ _ _ _ _ _ _ _ ↦ trivial

/-- Any singleton `{p}` is a subspace. -/
theorem isSubspace_singleton (p : P) : IsSubspace L ({p} : Set P) :=
  fun _ _ _ hpq hp hq _ _ _ _ ↦ absurd (hp.trans hq.symm) hpq

/-- An arbitrary indexed intersection of subspaces is a subspace. -/
theorem isSubspace_iInter {ι : Sort*} {S : ι → Set P} (h : ∀ i, IsSubspace L (S i)) :
    IsSubspace L (⋂ i, S i) :=
  fun _ _ _ hpq hp hq hpl hql r hr ↦ Set.mem_iInter.mpr fun i ↦
    h i hpq (Set.mem_iInter.mp hp i) (Set.mem_iInter.mp hq i) hpl hql r hr

/-- A set-indexed intersection of subspaces is a subspace. -/
theorem isSubspace_sInter {T : Set (Set P)} (h : ∀ S ∈ T, IsSubspace L S) :
    IsSubspace L (⋂₀ T) :=
  fun _ _ _ hpq hp hq hpl hql r hr S hS ↦ h S hS hpq (hp S hS) (hq S hS) hpl hql r hr

/-- The intersection of two subspaces is a subspace. -/
theorem isSubspace_inter {S T : Set P} (hS : IsSubspace L S) (hT : IsSubspace L T) :
    IsSubspace L (S ∩ T) :=
  fun _ _ _ hpq hp hq hpl hql r hr ↦
    ⟨hS hpq hp.1 hq.1 hpl hql r hr, hT hpq hp.2 hq.2 hpl hql r hr⟩

/-- In a partial linear configuration, the point set of any line `l` is a subspace. -/
theorem isSubspace_line [PartialLinear P L] (l : L) : IsSubspace L {p : P | p ∈ l} :=
  fun _ _ m hpq hp hq hpm hqm r hr ↦ by
    rwa [PartialLinear.eq_of_ne_point hpq hpm hqm hp hq] at hr

/-- In any polar space, the orthogonal complement `setPerp L T` of any point set `T` is a
subspace. -/
theorem isSubspace_setPerp [IsPolarSpace P L] (T : Set P) : IsSubspace L (setPerp L T) :=
  fun _ _ _ hpq hp hq hpl hql r hr t ht ↦
    IsPolarSpace.mem_of_collinear_two hpq hpl hql (hp t ht) (hq t ht) r hr

end

/-- A bundled subspace of `(P, L)`. -/
structure Subspace (P L : Type*) [Membership P L] where
  /-- Underlying point set. -/
  carrier : Set P
  /-- Closure under secant lines. -/
  isSubspace' : IsSubspace L carrier

namespace Subspace

section

variable {P L : Type*} [Membership P L]

/-- `SetLike` instance identifying a subspace with its point carrier. -/
instance instSetLike : SetLike (Subspace P L) P where
  coe U := U.carrier
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Two subspaces are equal iff they contain the same points. -/
@[ext] theorem ext {U V : Subspace P L} (h : ∀ x : P, x ∈ U ↔ x ∈ V) : U = V :=
  SetLike.ext h

/-- Subspace closure property exposed through `SetLike` membership. -/
theorem mem_of_line (U : Subspace P L) {p q : P} {l : L} (hpq : p ≠ q) (hp : p ∈ U) (hq : q ∈ U)
    (hpl : p ∈ l) (hql : q ∈ l) {r : P} (hr : r ∈ l) : r ∈ U :=
  U.isSubspace' hpq hp hq hpl hql r hr

end

end Subspace

/-- The subspace spanned by a point set `S : Set P` is the intersection of all subspaces
containing `S`. -/
def span {P : Type*} (L : Type*) [Membership P L] (S : Set P) : Subspace P L where
  carrier := ⋂ (U : Subspace P L) (_ : S ⊆ U), (U : Set P)
  isSubspace' := isSubspace_iInter fun U ↦ isSubspace_iInter fun _ ↦ U.isSubspace'

section

variable {P L : Type*} [Membership P L]

/-- Membership in `PolarSpace.span L S`. -/
theorem mem_span_iff {S : Set P} {x : P} :
    x ∈ span L S ↔ ∀ U : Subspace P L, S ⊆ U → x ∈ U := by
  change x ∈ ⋂ (U : Subspace P L) (_ : S ⊆ U), (U : Set P) ↔ _
  simp only [Set.mem_iInter, SetLike.mem_coe]

/-- A set `S` is contained in `PolarSpace.span L S`. -/
theorem subset_span (S : Set P) : S ⊆ span L S := fun _ hx ↦
  mem_span_iff.mpr fun _ hSU ↦ hSU hx

namespace Subspace

/-- Complete lattice instance on `PolarSpace.Subspace P L`. -/
instance instCompleteLattice : CompleteLattice (Subspace P L) where
  le U V := (U : Set P) ⊆ V
  lt U V := (U : Set P) ⊂ V
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Set.Subset.antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := Set.ssubset_iff_subset_ne.trans (by
    constructor
    · rintro ⟨h, hne⟩; exact ⟨h, fun h' ↦ hne (Set.Subset.antisymm h h')⟩
    · rintro ⟨h, hne⟩; exact ⟨h, fun h' ↦ hne (h' ▸ Set.Subset.rfl)⟩)
  bot := ⟨∅, isSubspace_empty⟩
  bot_le _ _ hx := hx.elim
  top := ⟨Set.univ, isSubspace_univ⟩
  le_top _ _ _ := trivial
  inf U V := ⟨U ∩ V, isSubspace_inter U.isSubspace' V.isSubspace'⟩
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sup U V := span L ((U : Set P) ∪ V)
  le_sup_left _ _ _ hx := subset_span _ (Or.inl hx)
  le_sup_right _ _ _ hx := subset_span _ (Or.inr hx)
  sup_le _ _ _ hUW hVW _ hx := mem_span_iff.mp hx _ (Set.union_subset hUW hVW)
  sSup S := span L (⋃ U ∈ S, (U : Set P))
  isLUB_sSup S :=
    ⟨fun U hU _ hx ↦ subset_span _ (Set.subset_biUnion_of_mem hU hx),
     fun W hW _ hx ↦ mem_span_iff.mp hx W (Set.iUnion₂_subset fun U hU ↦ hW hU)⟩
  sInf S := ⟨⋂ U ∈ S, (U : Set P),
    isSubspace_iInter fun U ↦ isSubspace_iInter fun _ ↦ U.isSubspace'⟩
  isGLB_sInf S :=
    ⟨fun U hU _ hx ↦ Set.mem_iInter₂.mp hx U hU,
     fun W hW _ hx ↦ Set.mem_iInter₂.mpr fun U hU ↦ hW hU hx⟩

@[simp, grind =] theorem coe_bot : ((⊥ : Subspace P L) : Set P) = ∅ := rfl

@[simp, grind =] theorem mem_bot {x : P} : x ∈ (⊥ : Subspace P L) ↔ False := Iff.rfl

@[simp, grind =] theorem coe_top : ((⊤ : Subspace P L) : Set P) = Set.univ := rfl

@[simp] theorem mem_top {x : P} : x ∈ (⊤ : Subspace P L) := trivial

@[simp, grind =] theorem coe_inf (U V : Subspace P L) :
    ((U ⊓ V : Subspace P L) : Set P) = (U : Set P) ∩ V := rfl

@[simp, grind =] theorem mem_inf {U V : Subspace P L} {x : P} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

/-- Characterization of `U ⊔ V` as the subspace span of `U ∪ V`. -/
theorem coe_sup_eq_span (U V : Subspace P L) : U ⊔ V = span L ((U : Set P) ∪ V) := rfl

end Subspace

/-- `PolarSpace.span L S ≤ U` iff `S ⊆ U`. -/
@[simp, grind =] theorem span_le_iff {S : Set P} {U : Subspace P L} : span L S ≤ U ↔ S ⊆ U :=
  ⟨fun h _ hx ↦ h (subset_span S hx), fun h _ hx ↦ mem_span_iff.mp hx U h⟩

/-- Monotonicity of `PolarSpace.span`. -/
theorem span_mono {S T : Set P} (h : S ⊆ T) : span L S ≤ span L T :=
  span_le_iff.mpr (h.trans (subset_span T))

/-- Spanning an existing subspace recovers it. -/
@[simp, grind =] theorem span_coe (U : Subspace P L) : span L (U : Set P) = U :=
  le_antisymm (span_le_iff.mpr Set.Subset.rfl) (subset_span (U : Set P))

end

/-- A point set `S : Set P` is *singular* if any two points of `S` are collinear. -/
def IsSingular {P : Type*} (L : Type*) [Membership P L] (S : Set P) : Prop :=
  ∀ ⦃p q : P⦄, p ∈ S → q ∈ S → Collinear L p q

section

variable {P L : Type*} [Membership P L]

/-- Explicit characterization of `PolarSpace.IsSingular`. -/
theorem isSingular_iff {S : Set P} :
    IsSingular L S ↔ ∀ ⦃p q : P⦄, p ∈ S → q ∈ S → Collinear L p q := Iff.rfl

/-- The empty set is singular. -/
theorem isSingular_empty : IsSingular L (∅ : Set P) := fun _ _ hp ↦ hp.elim

/-- In a polar space, any singleton `{p}` is singular. -/
theorem isSingular_singleton [IsPolarSpace P L] (p : P) : IsSingular L ({p} : Set P) := by
  intro _ _ hx hy
  rw [Set.mem_singleton_iff] at hx hy
  rw [hx, hy]
  exact IsPolarSpace.collinear_refl p

/-- Every subset of a singular set is singular. -/
theorem IsSingular.mono {S T : Set P} (h : S ⊆ T) (hT : IsSingular L T) : IsSingular L S :=
  fun _ _ hp hq ↦ hT (h hp) (h hq)

/-- Any line point set is singular. -/
theorem isSingular_line (l : L) : IsSingular L {p : P | p ∈ l} :=
  fun _ _ hp hq ↦ ⟨l, hp, hq⟩

/-- In a polar space, `span L S` is singular if and only if `S` is singular. -/
@[grind =] theorem isSingular_span_iff [IsPolarSpace P L] (S : Set P) :
    IsSingular L (span L S : Set P) ↔ IsSingular L S := by
  refine ⟨fun h ↦ h.mono (subset_span S), fun hS ↦ ?_⟩
  let perpS : Subspace P L := ⟨setPerp L S, isSubspace_setPerp S⟩
  have h1 : span L S ≤ perpS := span_le_iff.mpr fun p hp q hq ↦ hS hq hp
  let perpSpan : Subspace P L := ⟨setPerp L (span L S : Set P), isSubspace_setPerp _⟩
  have h2 : span L S ≤ perpSpan := span_le_iff.mpr fun p hp q hq ↦ (h1 hq p hp).symm
  exact fun _ _ hp hq ↦ h2 hq _ hp

end

/-- A bundled singular subspace of `(P, L)`: a subspace in which every pair of points is
collinear. -/
structure SingularSubspace (P L : Type*) [Membership P L] extends Subspace P L where
  /-- Pairwise collinearity of points in `carrier`. -/
  isSingular' : IsSingular L carrier

namespace SingularSubspace

section

variable {P L : Type*} [Membership P L]

/-- `SetLike` instance identifying a singular subspace with its point carrier. -/
instance instSetLike : SetLike (SingularSubspace P L) P where
  coe X := X.carrier
  coe_injective
    | ⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩, rfl => rfl

/-- `toSubspace` is injective on `SingularSubspace P L`. -/
theorem toSubspace_injective : Function.Injective (toSubspace : SingularSubspace P L → Subspace P L)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Two singular subspaces are equal iff they have the same points. -/
@[ext] theorem ext {X Y : SingularSubspace P L} (h : ∀ x : P, x ∈ X ↔ x ∈ Y) : X = Y :=
  SetLike.ext h

/-- Partial order on `SingularSubspace P L` by inclusion of point sets. -/
instance instPartialOrder : PartialOrder (SingularSubspace P L) where
  le X Y := (X : Set P) ⊆ Y
  lt X Y := (X : Set P) ⊂ Y
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Set.Subset.antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := Set.ssubset_iff_subset_ne.trans (by
    constructor
    · rintro ⟨h, hne⟩; exact ⟨h, fun h' ↦ hne (Set.Subset.antisymm h h')⟩
    · rintro ⟨h, hne⟩; exact ⟨h, fun h' ↦ hne (h' ▸ Set.Subset.rfl)⟩)

/-- Least element `⊥` (the empty singular subspace) in `SingularSubspace P L`. -/
instance instOrderBot : OrderBot (SingularSubspace P L) where
  bot := ⟨⊥, isSingular_empty⟩
  bot_le _ _ hx := hx.elim

/-- Meet semilattice structure on `SingularSubspace P L` given by intersection. -/
instance instSemilatticeInf : SemilatticeInf (SingularSubspace P L) where
  inf X Y := ⟨X.toSubspace ⊓ Y.toSubspace, X.isSingular'.mono fun _ hx ↦ hx.1⟩
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩

@[simp, grind =] theorem mem_toSubspace {X : SingularSubspace P L} {x : P} :
    x ∈ X.toSubspace ↔ x ∈ X := Iff.rfl

@[simp, grind =] theorem coe_toSubspace (X : SingularSubspace P L) :
    (X.toSubspace : Set P) = X := rfl

@[simp, grind =] theorem toSubspace_le_iff {X Y : SingularSubspace P L} :
    X.toSubspace ≤ Y.toSubspace ↔ X ≤ Y := Iff.rfl

@[simp, grind =] theorem coe_bot : ((⊥ : SingularSubspace P L) : Set P) = ∅ := rfl

@[simp, grind =] theorem mem_bot {x : P} : x ∈ (⊥ : SingularSubspace P L) ↔ False := Iff.rfl

@[simp, grind =] theorem toSubspace_bot :
    (⊥ : SingularSubspace P L).toSubspace = ⊥ := rfl

@[simp, grind =] theorem coe_inf (X Y : SingularSubspace P L) :
    ((X ⊓ Y : SingularSubspace P L) : Set P) = (X : Set P) ∩ Y := rfl

@[simp, grind =] theorem mem_inf {X Y : SingularSubspace P L} {x : P} :
    x ∈ X ⊓ Y ↔ x ∈ X ∧ x ∈ Y := Iff.rfl

@[simp, grind =] theorem toSubspace_inf (X Y : SingularSubspace P L) :
    (X ⊓ Y).toSubspace = X.toSubspace ⊓ Y.toSubspace := rfl

/-- Line closure property for singular subspaces. -/
theorem mem_of_line (X : SingularSubspace P L) {p q : P} {l : L} (hpq : p ≠ q) (hp : p ∈ X)
    (hq : q ∈ X) (hpl : p ∈ l) (hql : q ∈ l) {r : P} (hr : r ∈ l) : r ∈ X :=
  X.toSubspace.mem_of_line hpq hp hq hpl hql hr

/-- Every pair of points in a singular subspace is collinear. -/
theorem collinear (X : SingularSubspace P L) {p q : P} (hp : p ∈ X) (hq : q ∈ X) :
    Collinear L p q :=
  X.isSingular' hp hq

end

/-- Singular subspace `{p}` corresponding to a point `p : P`. -/
def pointSubspace {P : Type*} (L : Type*) [Membership P L] [IsPolarSpace P L] (p : P) :
    SingularSubspace P L where
  carrier := {p}
  isSubspace' := isSubspace_singleton p
  isSingular' := isSingular_singleton p

section

variable {P L : Type*} [Membership P L]

@[simp, grind =] theorem mem_pointSubspace_iff [IsPolarSpace P L] {p q : P} :
    q ∈ pointSubspace L p ↔ q = p := Iff.rfl

@[simp] theorem coe_pointSubspace [IsPolarSpace P L] (p : P) :
    (pointSubspace L p : Set P) = {p} := rfl

/-- `pointSubspace L` is injective. -/
theorem pointSubspace_injective [IsPolarSpace P L] :
    Function.Injective (pointSubspace L : P → SingularSubspace P L) := fun _ _ h ↦
  (mem_pointSubspace_iff (L := L)).mp (h ▸ rfl)

@[simp] theorem pointSubspace_le_iff [IsPolarSpace P L] {p : P} {X : SingularSubspace P L} :
    pointSubspace L p ≤ X ↔ p ∈ X :=
  Set.singleton_subset_iff

end

/-- Singular subspace `{p | p ∈ l}` corresponding to a line `l : L`. -/
def lineSubspace {P : Type*} (L : Type*) [Membership P L] [PartialLinear P L] (l : L) :
    SingularSubspace P L where
  carrier := {p : P | p ∈ l}
  isSubspace' := isSubspace_line l
  isSingular' := isSingular_line l

section

variable {P L : Type*} [Membership P L]

@[simp, grind =] theorem mem_lineSubspace_iff [PartialLinear P L] {l : L} {p : P} :
    p ∈ lineSubspace L l ↔ p ∈ l := Iff.rfl

/-- `lineSubspace L` is injective in any polar space. -/
theorem lineSubspace_injective [IsPolarSpace P L] :
    Function.Injective (lineSubspace L : L → SingularSubspace P L) := fun l₁ l₂ h ↦ by
  obtain ⟨p₁, p₂, _, hp₁, hp₂, _, hne, _⟩ := IsPolarSpace.three_le_pointsOn (P := P) l₁
  have hp₁' : p₁ ∈ l₂ :=
    (mem_lineSubspace_iff (L := L)).mp (h ▸ (mem_lineSubspace_iff (L := L)).mpr hp₁)
  have hp₂' : p₂ ∈ l₂ :=
    (mem_lineSubspace_iff (L := L)).mp (h ▸ (mem_lineSubspace_iff (L := L)).mpr hp₂)
  exact PartialLinear.eq_of_ne_point hne hp₁ hp₂ hp₁' hp₂'

/-- Two singular subspaces `X` and `Y` are *perpendicular* (`X.IsPerp Y`) when every point of `X`
is collinear with every point of `Y`. -/
def IsPerp (X Y : SingularSubspace P L) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, Collinear L x y

/-- Explicit characterization of `PolarSpace.SingularSubspace.IsPerp`. -/
theorem isPerp_iff {X Y : SingularSubspace P L} :
    X.IsPerp Y ↔ ∀ x ∈ X, ∀ y ∈ Y, Collinear L x y := Iff.rfl

/-- Symmetry of perpendicularity on singular subspaces. -/
theorem IsPerp.symm {X Y : SingularSubspace P L} (h : X.IsPerp Y) : Y.IsPerp X :=
  fun y hy x hx ↦ (h x hx y hy).symm

/-- Symmetric equivalence `X.IsPerp Y ↔ Y.IsPerp X`. -/
theorem isPerp_comm {X Y : SingularSubspace P L} : X.IsPerp Y ↔ Y.IsPerp X :=
  ⟨IsPerp.symm, IsPerp.symm⟩

/-- Monotonicity of perpendicularity under inclusion of singular subspaces. -/
theorem IsPerp.mono {X₁ X₂ Y₁ Y₂ : SingularSubspace P L} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂)
    (h : X₂.IsPerp Y₂) : X₁.IsPerp Y₁ :=
  fun x hx y hy ↦ h x (hX hx) y (hY hy)

/-- The empty singular subspace `⊥` is perpendicular to every singular subspace. -/
theorem bot_isPerp (X : SingularSubspace P L) : (⊥ : SingularSubspace P L).IsPerp X :=
  fun _ hx ↦ hx.elim

/-- Every singular subspace is perpendicular to itself. -/
theorem self_isPerp (X : SingularSubspace P L) : X.IsPerp X :=
  fun _ hx _ hy ↦ X.collinear hx hy

/-- The subspace `setPerp L X` orthogonal to a singular subspace `X`. -/
def setPerpSubspace [IsPolarSpace P L] (X : SingularSubspace P L) : Subspace P L where
  carrier := setPerp L (X : Set P)
  isSubspace' := isSubspace_setPerp (X : Set P)

@[simp, grind =] theorem mem_setPerpSubspace_iff [IsPolarSpace P L] {X : SingularSubspace P L}
    {y : P} : y ∈ X.setPerpSubspace ↔ ∀ x ∈ X, Collinear L x y := Iff.rfl

/-- Every singular subspace is contained in its own orthogonal complement. -/
theorem le_setPerpSubspace [IsPolarSpace P L] (X : SingularSubspace P L) :
    X.toSubspace ≤ X.setPerpSubspace :=
  fun _ hx _ hy ↦ X.collinear hy hx

/-- Perpendicularity `X.IsPerp Y` holds iff `Y` is contained in `X^⊥`. -/
theorem isPerp_iff_le_setPerpSubspace [IsPolarSpace P L] {X Y : SingularSubspace P L} :
    X.IsPerp Y ↔ Y.toSubspace ≤ X.setPerpSubspace :=
  ⟨fun h _ hy _ hx ↦ h _ hx _ hy, fun h _ hx _ hy ↦ h hy _ hx⟩

/-- Intersection `Y ∩ X^⊥` of a singular subspace `Y` with `X^⊥`, as a singular subspace. -/
def infSetPerp [IsPolarSpace P L] (Y X : SingularSubspace P L) : SingularSubspace P L where
  toSubspace := Y.toSubspace ⊓ X.setPerpSubspace
  isSingular' := Y.isSingular'.mono fun _ hx ↦ hx.1

@[simp, grind =] theorem mem_infSetPerp_iff [IsPolarSpace P L] {Y X : SingularSubspace P L}
    {z : P} : z ∈ Y.infSetPerp X ↔ z ∈ Y ∧ ∀ x ∈ X, Collinear L x z := Iff.rfl

/-- `Y ∩ X^⊥` is contained in `Y`. -/
theorem infSetPerp_le [IsPolarSpace P L] (Y X : SingularSubspace P L) : Y.infSetPerp X ≤ Y :=
  fun _ hz ↦ hz.1

/-- `X` is perpendicular to `Y ∩ X^⊥`. -/
theorem isPerp_infSetPerp [IsPolarSpace P L] (X Y : SingularSubspace P L) :
    X.IsPerp (Y.infSetPerp X) :=
  fun x hx _ hy ↦ hy.2 x hx

/-- Join of two perpendicular singular subspaces `X` and `Y`. -/
def supOfIsPerp [IsPolarSpace P L] {X Y : SingularSubspace P L} (h : X.IsPerp Y) :
    SingularSubspace P L where
  toSubspace := X.toSubspace ⊔ Y.toSubspace
  isSingular' := by
    change IsSingular L ((X.toSubspace ⊔ Y.toSubspace : Subspace P L) : Set P)
    rw [Subspace.coe_sup_eq_span, isSingular_span_iff]
    rintro p q (hp | hp) (hq | hq)
    · exact X.collinear hp hq
    · exact h p hp q hq
    · exact (h q hq p hp).symm
    · exact Y.collinear hp hq

@[simp, grind =] theorem toSubspace_supOfIsPerp [IsPolarSpace P L] {X Y : SingularSubspace P L}
    (h : X.IsPerp Y) : (supOfIsPerp h).toSubspace = X.toSubspace ⊔ Y.toSubspace := rfl

/-- Left summand inclusion into `supOfIsPerp h`. -/
theorem le_supOfIsPerp_left [IsPolarSpace P L] {X Y : SingularSubspace P L} (h : X.IsPerp Y) :
    X ≤ supOfIsPerp h :=
  le_sup_left (a := X.toSubspace) (b := Y.toSubspace)

/-- Right summand inclusion into `supOfIsPerp h`. -/
theorem le_supOfIsPerp_right [IsPolarSpace P L] {X Y : SingularSubspace P L} (h : X.IsPerp Y) :
    Y ≤ supOfIsPerp h :=
  le_sup_right (a := X.toSubspace) (b := Y.toSubspace)

/-- Universal property of `supOfIsPerp h` as the join of `X` and `Y`. -/
theorem supOfIsPerp_le [IsPolarSpace P L] {X Y Z : SingularSubspace P L} (h : X.IsPerp Y)
    (hX : X ≤ Z) (hY : Y ≤ Z) : supOfIsPerp h ≤ Z :=
  sup_le (a := X.toSubspace) (b := Y.toSubspace) (c := Z.toSubspace)
    (toSubspace_le_iff.mpr hX) (toSubspace_le_iff.mpr hY)

/-- Commutativity of `supOfIsPerp`. -/
theorem supOfIsPerp_comm [IsPolarSpace P L] {X Y : SingularSubspace P L} (h : X.IsPerp Y) :
    supOfIsPerp h = supOfIsPerp h.symm :=
  toSubspace_injective (sup_comm X.toSubspace Y.toSubspace)

/-- The projection subspace `X^Y := ⟨X, Y ∩ X^⊥⟩` of `Y` onto `X` (Pasini/Tits notation). -/
def projSubspace [IsPolarSpace P L] (X Y : SingularSubspace P L) : SingularSubspace P L :=
  supOfIsPerp (isPerp_infSetPerp X Y)

/-- Definitional unfolding of `projSubspace`. -/
theorem projSubspace_def [IsPolarSpace P L] (X Y : SingularSubspace P L) :
    projSubspace X Y = supOfIsPerp (isPerp_infSetPerp X Y) := rfl

/-- `X` is contained in `X^Y`. -/
theorem le_projSubspace [IsPolarSpace P L] (X Y : SingularSubspace P L) :
    X ≤ X.projSubspace Y :=
  le_supOfIsPerp_left _

/-- `Y ∩ X^⊥` is contained in `X^Y`. -/
theorem infSetPerp_le_projSubspace [IsPolarSpace P L] (X Y : SingularSubspace P L) :
    Y.infSetPerp X ≤ X.projSubspace Y :=
  le_supOfIsPerp_right _

/-- `X` is perpendicular to `X^Y`. -/
theorem isPerp_projSubspace [IsPolarSpace P L] (X Y : SingularSubspace P L) :
    X.IsPerp (X.projSubspace Y) := by
  intro x hx z hz
  exact (X.projSubspace Y).collinear (le_projSubspace X Y hx) hz

end

end SingularSubspace

end SubspaceAndSingular

section VeblenYoungAndProjectivity

/-- Singular Veblen–Young (Pasch) property: inside any singular subspace (pairwise collinear
points), intersecting secants `p ∈ line(a, b) ∩ line(c, d)` force `line(a, c)` to meet
`line(b, d)`. -/
class HasSingularVeblenYoung (P L : Type*) [Membership P L] : Prop where
  /-- Veblen–Young triangle intersection on pairwise collinear points. -/
  veblen_young : ∀ ⦃a b c d p : P⦄ ⦃lab lcd : L⦄,
    Collinear L a c → Collinear L a d → Collinear L b c → Collinear L b d →
    a ≠ b → c ≠ d → a ≠ c → p ≠ b →
    a ∈ lab → b ∈ lab → p ∈ lab →
    c ∈ lcd → d ∈ lcd → p ∈ lcd →
    ∃ (q : P) (lac lbd : L), a ∈ lac ∧ c ∈ lac ∧ b ∈ lbd ∧ d ∈ lbd ∧ q ∈ lac ∧ q ∈ lbd

end VeblenYoungAndProjectivity

end PolarSpace

namespace Configuration

/-- Every thick generalized quadrangle automatically satisfies `PolarSpace.HasSingularVeblenYoung`
(singular subspaces have no proper triangles). -/
theorem IsGeneralizedQuadrangle.hasSingularVeblenYoung {P L : Type*} [Membership P L]
    [hQ : IsGeneralizedQuadrangle P L] : PolarSpace.HasSingularVeblenYoung P L where
  veblen_young {_ _ c d _ _ _} hac had hbc hbd hab _ _ _ ha hb _ _ _ _ := by
    have hcl : c ∈ _ := IsGeneralizedQuadrangle.mem_of_collinear_of_collinear hab ha hb hac.symm
      hbc.symm
    have hdl : d ∈ _ := IsGeneralizedQuadrangle.mem_of_collinear_of_collinear hab ha hb had.symm
      hbd.symm
    exact ⟨_, _, _, ha, hcl, hb, hdl, ha, ha⟩

end Configuration

namespace PolarSpace

open Configuration

section VeblenYoungAndProjectivity

variable {P L : Type*} [Membership P L]

namespace SingularSubspace

section JoinAndModularity

variable [IsPolarSpace P L] [HasSingularVeblenYoung P L]

private def pointConeSet (A : SingularSubspace P L) (b : P) : Set P :=
  {z : P | z ∈ A ∨ z = b ∨ ∃ a ∈ A, a ≠ b ∧ ∃ l : L, a ∈ l ∧ b ∈ l ∧ z ∈ l}

omit [IsPolarSpace P L] [HasSingularVeblenYoung P L] in
private lemma mem_pointConeSet_left {A : SingularSubspace P L} {b z : P} (hz : z ∈ A) :
    z ∈ pointConeSet A b := Or.inl hz

omit [IsPolarSpace P L] [HasSingularVeblenYoung P L] in
private lemma mem_pointConeSet_right (A : SingularSubspace P L) (b : P) : b ∈ pointConeSet A b :=
  Or.inr (Or.inl rfl)

private lemma isSubspace_pointConeSet (A : SingularSubspace P L) (b : P)
    (hb : ∀ a ∈ A, Collinear L a b) : IsSubspace L (pointConeSet A b) := by
  by_cases hbA : b ∈ A
  · have h_eq : pointConeSet A b = (A : Set P) := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ Or.inl hz⟩
      rcases hz with hz | rfl | ⟨a, haA, hab, l, hal, hbl, hzl⟩
      · exact hz
      · exact hbA
      · exact A.mem_of_line hab haA hbA hal hbl hzl
    rw [h_eq]
    exact A.isSubspace'
  · have helper_step : ∀ {x y : P} {m : L}, x ≠ y → x ∈ A →
        (∃ a ∈ A, a ≠ b ∧ ∃ l : L, a ∈ l ∧ b ∈ l ∧ y ∈ l) →
        x ∈ m → y ∈ m → ∀ z ∈ m, z ∈ pointConeSet A b := by
      intro x y m hxy hx ⟨a, haA, hab, l, hal, hbl, hyl⟩ hxm hym z hzm
      by_cases hzx : z = x; · exact hzx ▸ Or.inl hx
      by_cases hzy : z = y; · exact hzy ▸ Or.inr (Or.inr ⟨a, haA, hab, l, hal, hbl, hyl⟩)
      by_cases hml : m = l
      · rcases hml with rfl; exact Or.inr (Or.inr ⟨a, haA, hab, m, hal, hbl, hzm⟩)
      by_cases hax : a = x
      · subst hax; exact absurd (PartialLinear.eq_of_ne_point hxy hxm hym hal hyl) hml
      by_cases hyb : y = b
      · have hxb : x ≠ b := fun h ↦ hbA (h ▸ hx)
        exact Or.inr (Or.inr ⟨x, hx, hxb, m, hxm, hyb ▸ hym, hzm⟩)
      by_cases hya : y = a
      · exact Or.inl (A.mem_of_line hxy hx (hya ▸ haA) hxm hym hzm)
      have ha_col : ∀ w ∈ m, Collinear L a w :=
        IsPolarSpace.mem_of_collinear_two hxy hxm hym (A.collinear haA hx) ⟨l, hal, hyl⟩
      have hb_col : ∀ w ∈ m, Collinear L b w :=
        IsPolarSpace.mem_of_collinear_two hxy hxm hym (hb x hx).symm ⟨l, hbl, hyl⟩
      obtain ⟨q, lac, lbd, halac, hxlac, hblbd, hzlbd, hqlac, hqlbd⟩ :=
        HasSingularVeblenYoung.veblen_young (P := P) (L := L)
          (a := a) (b := b) (c := x) (d := z) (p := y) (lab := l) (lcd := m)
          (A.collinear haA hx) (ha_col z hzm) (hb x hx).symm (hb_col z hzm)
          hab (Ne.symm hzx) hax hyb hal hbl hyl hxm hzm hym
      have hqA : q ∈ A := A.mem_of_line hax haA hx halac hxlac hqlac
      have hqb : q ≠ b := fun h ↦ hbA (h ▸ hqA)
      exact Or.inr (Or.inr ⟨q, hqA, hqb, lbd, hqlbd, hblbd, hzlbd⟩)
    intro x y m hxy hx hy hxm hym z hzm
    rcases hx with hxA | rfl | ⟨a₁, ha₁, hab₁, l₁, hal₁, hbl₁, hxl₁⟩
    · rcases hy with hyA | rfl | hyL
      · exact Or.inl (A.mem_of_line hxy hxA hyA hxm hym hzm)
      · exact Or.inr (Or.inr ⟨x, hxA, hxy, m, hxm, hym, hzm⟩)
      · exact helper_step hxy hxA hyL hxm hym z hzm
    · rcases hy with hyA | rfl | ⟨a₂, ha₂, hab₂, l₂, hal₂, hbl₂, hyl₂⟩
      · exact Or.inr (Or.inr ⟨y, hyA, hxy.symm, m, hym, hxm, hzm⟩)
      · exact absurd rfl hxy
      · have hml : m = l₂ := PartialLinear.eq_of_ne_point hxy hxm hym hbl₂ hyl₂
        exact Or.inr (Or.inr ⟨a₂, ha₂, hab₂, l₂, hal₂, hbl₂, hml ▸ hzm⟩)
    · rcases hy with hyA | rfl | ⟨a₂, ha₂, hab₂, l₂, hal₂, hbl₂, hyl₂⟩
      · exact helper_step hxy.symm hyA ⟨a₁, ha₁, hab₁, l₁, hal₁, hbl₁, hxl₁⟩ hym hxm z hzm
      · have hml : m = l₁ := PartialLinear.eq_of_ne_point hxy hxm hym hxl₁ hbl₁
        exact Or.inr (Or.inr ⟨a₁, ha₁, hab₁, l₁, hal₁, hbl₁, hml ▸ hzm⟩)
      · by_cases hxA : x ∈ A
        · exact helper_step hxy hxA ⟨a₂, ha₂, hab₂, l₂, hal₂, hbl₂, hyl₂⟩ hxm hym z hzm
        by_cases hyA : y ∈ A
        · exact helper_step hxy.symm hyA ⟨a₁, ha₁, hab₁, l₁, hal₁, hbl₁, hxl₁⟩ hym hxm z hzm
        by_cases hl₁₂ : l₁ = l₂
        · rcases hl₁₂ with rfl
          have hml : m = l₁ := PartialLinear.eq_of_ne_point hxy hxm hym hxl₁ hyl₂
          exact Or.inr (Or.inr ⟨a₁, ha₁, hab₁, l₁, hal₁, hbl₁, hml ▸ hzm⟩)
        by_cases hxb : x = b
        · have hml : m = l₂ := PartialLinear.eq_of_ne_point hxy hxm hym (hxb ▸ hbl₂) hyl₂
          exact Or.inr (Or.inr ⟨a₂, ha₂, hab₂, l₂, hal₂, hbl₂, hml ▸ hzm⟩)
        by_cases hyb : y = b
        · have hml : m = l₁ := PartialLinear.eq_of_ne_point hxy hxm hym hxl₁ (hyb ▸ hbl₁)
          exact Or.inr (Or.inr ⟨a₁, ha₁, hab₁, l₁, hal₁, hbl₁, hml ▸ hzm⟩)
        have ha₁₂ : a₁ ≠ a₂ := fun heq ↦
          hl₁₂ (PartialLinear.eq_of_ne_point hab₁ hal₁ hbl₁ (heq ▸ hal₂) hbl₂)
        have hx_a₂ : Collinear L x a₂ :=
          (IsPolarSpace.mem_of_collinear_two hab₁ hal₁ hbl₁
            (A.collinear ha₁ ha₂).symm (hb a₂ ha₂) x hxl₁).symm
        have hy_a₁ : Collinear L y a₁ :=
          (IsPolarSpace.mem_of_collinear_two hab₂ hal₂ hbl₂
            (A.collinear ha₂ ha₁).symm (hb a₁ ha₁) y hyl₂).symm
        have hxa₁ : x ≠ a₁ := fun h ↦ hxA (h ▸ ha₁)
        have hya₂ : y ≠ a₂ := fun h ↦ hyA (h ▸ ha₂)
        obtain ⟨q, lxy, la₁₂, hxlxy, hylxy, ha₁l', ha₂l', hqlxy, hqla₁₂⟩ :=
          HasSingularVeblenYoung.veblen_young (P := P) (L := L)
            (a := x) (b := a₁) (c := y) (d := a₂) (p := b) (lab := l₁) (lcd := l₂)
            ⟨m, hxm, hym⟩ hx_a₂ hy_a₁.symm (A.collinear ha₁ ha₂)
            hxa₁ hya₂ hxy hab₁.symm hxl₁ hal₁ hbl₁ hyl₂ hal₂ hbl₂
        have hm_eq : m = lxy := PartialLinear.eq_of_ne_point hxy hxm hym hxlxy hylxy
        have hqm : q ∈ m := hm_eq ▸ hqlxy
        have hqA : q ∈ A := A.mem_of_line ha₁₂ ha₁ ha₂ ha₁l' ha₂l' hqla₁₂
        have hqx : q ≠ x := fun h ↦ hxA (h ▸ hqA)
        exact helper_step hqx hqA ⟨a₁, ha₁, hab₁, l₁, hal₁, hbl₁, hxl₁⟩ hqm hxm z hzm

/-- Pointwise membership characterization of joining a singular subspace `A` with a collinear
point `b`. -/
theorem mem_supOfIsPerp_pointSubspace_iff {A : SingularSubspace P L} {b z : P}
    (h : A.IsPerp (pointSubspace L b)) :
    z ∈ supOfIsPerp h ↔
      z ∈ A ∨ z = b ∨ ∃ a ∈ A, a ≠ b ∧ ∃ l : L, a ∈ l ∧ b ∈ l ∧ z ∈ l := by
  let U : Subspace P L := ⟨pointConeSet A b, isSubspace_pointConeSet A b fun a ha ↦ h a ha b rfl⟩
  have hU_eq : (supOfIsPerp h).toSubspace = U := by
    refine le_antisymm ?_ ?_
    · rw [toSubspace_supOfIsPerp]
      refine sup_le (fun a ha ↦ mem_pointConeSet_left ha) (fun y hy ↦ ?_)
      rw [(mem_pointSubspace_iff (L := L)).mp hy]
      exact mem_pointConeSet_right A b
    · rintro w (hw | rfl | ⟨a, ha, hab, l, hal, hbl, hwl⟩)
      · exact le_supOfIsPerp_left h hw
      · exact le_supOfIsPerp_right h rfl
      · exact (supOfIsPerp h).mem_of_line hab (le_supOfIsPerp_left h ha)
          (le_supOfIsPerp_right h rfl) hal hbl hwl
  exact Set.ext_iff.mp (congrArg SetLike.coe hU_eq) z

/-- Joining a singular subspace `A` with a collinear point `b ∉ A` covers `A` in
`SingularSubspace P L`. -/
theorem covBy_supOfIsPerp_pointSubspace {A : SingularSubspace P L} {b : P} (hbA : b ∉ A)
    (h : A.IsPerp (pointSubspace L b)) : A ⋖ supOfIsPerp h := by
  refine ⟨⟨le_supOfIsPerp_left h, fun hBA ↦ hbA (hBA (le_supOfIsPerp_right h rfl))⟩,
    fun C hAC hCB ↦ ?_⟩
  have hbC : b ∈ C := by
    obtain ⟨c, hcC, hcA⟩ : ∃ c ∈ C, c ∉ A := by
      by_contra hnone
      push Not at hnone
      exact hAC.not_ge hnone
    rcases (mem_supOfIsPerp_pointSubspace_iff h).mp (hCB.le hcC) with hcA' | hc_eq |
        ⟨a, haA, _, l, hal, hbl, hcl⟩
    · exact absurd hcA' hcA
    · exact hc_eq ▸ hcC
    · exact C.mem_of_line (fun h' : a = c ↦ hcA (h' ▸ haA)) (hAC.le haA) hcC hal hcl hbl
  exact hCB.not_ge (supOfIsPerp_le h hAC.le (pointSubspace_le_iff.mpr hbC))

/-- If `A ⋖ B` and `b ∈ B \ A`, then `B` equals the singular join of `A` and `{b}`. -/
theorem supOfIsPerp_pointSubspace_eq_of_covBy {A B : SingularSubspace P L} (hAB : A ⋖ B)
    {b : P} (hbB : b ∈ B) (hbA : b ∉ A) :
    supOfIsPerp (fun _ ha _ hy ↦ (mem_pointSubspace_iff (L := L)).mp hy ▸
      B.collinear (hAB.le ha) hbB) = B := by
  have hperp : A.IsPerp (pointSubspace L b) :=
    fun _ ha _ hy ↦ (mem_pointSubspace_iff (L := L)).mp hy ▸ B.collinear (hAB.le ha) hbB
  refine le_antisymm (supOfIsPerp_le hperp hAB.le (pointSubspace_le_iff.mpr hbB)) ?_
  by_contra hnot
  have hlt : supOfIsPerp hperp < B :=
    lt_of_le_not_ge (supOfIsPerp_le hperp hAB.le (pointSubspace_le_iff.mpr hbB)) hnot
  exact hAB.2 (covBy_supOfIsPerp_pointSubspace hbA hperp).lt hlt

private def joinSet (X Y : SingularSubspace P L) : Set P :=
  {z : P | z ∈ X ∨ z ∈ Y ∨ ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ ∃ l : L, x ∈ l ∧ y ∈ l ∧ z ∈ l}

omit [IsPolarSpace P L] [HasSingularVeblenYoung P L] in
private lemma pointConeSet_subset_joinSet {X Y : SingularSubspace P L} {y : P} (hy : y ∈ Y) :
    pointConeSet X y ⊆ joinSet X Y := by
  rintro z (hz | rfl | ⟨x, hx, hxy, l, hxl, hyl, hzl⟩)
  · exact Or.inl hz
  · exact Or.inr (Or.inl hy)
  · exact Or.inr (Or.inr ⟨x, hx, y, hy, hxy, l, hxl, hyl, hzl⟩)

private lemma isSubspace_joinSet {X Y : SingularSubspace P L} (h : X.IsPerp Y) :
    IsSubspace L (joinSet X Y) := by
  intro p q m hpq hp hq hpm hqm z hzm
  have mem_cone_of_not_mem : ∀ {w : P}, w ∈ joinSet X Y → w ∉ X →
      ∃ y ∈ Y, w ∈ pointConeSet X y := by
    intro w hw hwX
    rcases hw with hwX' | hwY | ⟨x, hx, y, hy, hxy, l, hxl, hyl, hwl⟩
    · exact absurd hwX' hwX
    · exact ⟨w, hwY, Or.inr (Or.inl rfl)⟩
    · exact ⟨y, hy, Or.inr (Or.inr ⟨x, hx, hxy, l, hxl, hyl, hwl⟩)⟩
  by_cases hpX : p ∈ X <;> by_cases hqX : q ∈ X
  · exact Or.inl (X.mem_of_line hpq hpX hqX hpm hqm hzm)
  · obtain ⟨y, hyY, hq_cone⟩ := mem_cone_of_not_mem hq hqX
    have hy_perp : X.IsPerp (pointSubspace L y) :=
      fun x hx w hw ↦ (mem_pointSubspace_iff (L := L)).mp hw ▸ h x hx y hyY
    let A := supOfIsPerp hy_perp
    have hpA : p ∈ A := le_supOfIsPerp_left hy_perp hpX
    have hqA : q ∈ A := (mem_supOfIsPerp_pointSubspace_iff hy_perp).mpr hq_cone
    exact pointConeSet_subset_joinSet hyY ((mem_supOfIsPerp_pointSubspace_iff hy_perp).mp
      (A.mem_of_line hpq hpA hqA hpm hqm hzm))
  · obtain ⟨y, hyY, hp_cone⟩ := mem_cone_of_not_mem hp hpX
    have hy_perp : X.IsPerp (pointSubspace L y) :=
      fun x hx w hw ↦ (mem_pointSubspace_iff (L := L)).mp hw ▸ h x hx y hyY
    let A := supOfIsPerp hy_perp
    have hpA : p ∈ A := (mem_supOfIsPerp_pointSubspace_iff hy_perp).mpr hp_cone
    have hqA : q ∈ A := le_supOfIsPerp_left hy_perp hqX
    exact pointConeSet_subset_joinSet hyY ((mem_supOfIsPerp_pointSubspace_iff hy_perp).mp
      (A.mem_of_line hpq hpA hqA hpm hqm hzm))
  · obtain ⟨y₁, hy₁, hp_cone⟩ := mem_cone_of_not_mem hp hpX
    obtain ⟨y₂, hy₂, hq_cone⟩ := mem_cone_of_not_mem hq hqX
    have hy₁_perp : X.IsPerp (pointSubspace L y₁) :=
      fun x hx w hw ↦ (mem_pointSubspace_iff (L := L)).mp hw ▸ h x hx y₁ hy₁
    let A₁ := supOfIsPerp hy₁_perp
    have hA₁_perp : A₁.IsPerp (pointSubspace L y₂) := by
      refine isPerp_comm.mp (isPerp_iff_le_setPerpSubspace.mpr ?_)
      rw [toSubspace_supOfIsPerp]
      refine sup_le ?_ ?_
      · intro x hx w hw
        rw [(mem_pointSubspace_iff (L := L)).mp hw]
        exact (h x hx y₂ hy₂).symm
      · intro u hu w hw
        rw [(mem_pointSubspace_iff (L := L)).mp hu, (mem_pointSubspace_iff (L := L)).mp hw]
        exact Y.collinear hy₂ hy₁
    let A₂ := supOfIsPerp hA₁_perp
    have hpA₂ : p ∈ A₂ := le_supOfIsPerp_left hA₁_perp
      ((mem_supOfIsPerp_pointSubspace_iff hy₁_perp).mpr hp_cone)
    have hqA₂ : q ∈ A₂ := by
      have hy₂_perp : X.IsPerp (pointSubspace L y₂) :=
        fun x hx w hw ↦ (mem_pointSubspace_iff (L := L)).mp hw ▸ h x hx y₂ hy₂
      have hle : supOfIsPerp hy₂_perp ≤ A₂ :=
        supOfIsPerp_le hy₂_perp ((le_supOfIsPerp_left hy₁_perp).trans (le_supOfIsPerp_left _))
          (le_supOfIsPerp_right hA₁_perp)
      exact hle ((mem_supOfIsPerp_pointSubspace_iff hy₂_perp).mpr hq_cone)
    have hzA₂ : z ∈ A₂ := A₂.mem_of_line hpq hpA₂ hqA₂ hpm hqm hzm
    rcases (mem_supOfIsPerp_pointSubspace_iff hA₁_perp).mp hzA₂ with hz₁ | hz_eq |
        ⟨u, hu₁, huy₂, m', hum', hy₂m', hzm'⟩
    · exact pointConeSet_subset_joinSet hy₁ ((mem_supOfIsPerp_pointSubspace_iff hy₁_perp).mp hz₁)
    · exact Or.inr (Or.inl (hz_eq ▸ hy₂))
    · rcases (mem_supOfIsPerp_pointSubspace_iff hy₁_perp).mp hu₁ with huX | rfl |
          ⟨x₁, hx₁, hx₁y₁, l₁, hx₁l₁, hy₁l₁, hul₁⟩
      · exact Or.inr (Or.inr ⟨u, huX, y₂, hy₂, huy₂, m', hum', hy₂m', hzm'⟩)
      · exact Or.inr (Or.inl (Y.mem_of_line huy₂ hy₁ hy₂ hum' hy₂m' hzm'))
      · by_cases hy₁₂ : y₁ = y₂
        · subst hy₁₂
          have hm'_eq : m' = l₁ := PartialLinear.eq_of_ne_point huy₂ hum' hy₂m' hul₁ hy₁l₁
          exact Or.inr (Or.inr ⟨x₁, hx₁, y₁, hy₁, hx₁y₁, l₁, hx₁l₁, hy₁l₁, hm'_eq ▸ hzm'⟩)
        by_cases hzy₂ : z = y₂; · exact Or.inr (Or.inl (hzy₂ ▸ hy₂))
        by_cases hzx₁ : z = x₁; · exact Or.inl (hzx₁ ▸ hx₁)
        by_cases hux₁ : u = x₁
        · exact Or.inr (Or.inr ⟨u, hux₁ ▸ hx₁, y₂, hy₂, huy₂, m', hum', hy₂m', hzm'⟩)
        by_cases huy₁ : u = y₁
        · exact Or.inr (Or.inl (Y.mem_of_line huy₂ (huy₁ ▸ hy₁) hy₂ hum' hy₂m' hzm'))
        have hx₁A₂ : x₁ ∈ A₂ := (le_supOfIsPerp_left hA₁_perp) (le_supOfIsPerp_left hy₁_perp hx₁)
        have hy₁A₂ : y₁ ∈ A₂ :=
          (le_supOfIsPerp_left hA₁_perp) (le_supOfIsPerp_right hy₁_perp rfl)
        have hy₂A₂ : y₂ ∈ A₂ := le_supOfIsPerp_right hA₁_perp rfl
        obtain ⟨q', lac, lbd, hx₁l, hzl, hy₁l, hy₂l, hq'l, hq'l'⟩ :=
          HasSingularVeblenYoung.veblen_young (P := P) (L := L)
            (a := x₁) (b := y₁) (c := z) (d := y₂) (p := u) (lab := l₁) (lcd := m')
            (A₂.collinear hx₁A₂ hzA₂) (A₂.collinear hx₁A₂ hy₂A₂)
            (A₂.collinear hy₁A₂ hzA₂) (Y.collinear hy₁ hy₂)
            hx₁y₁ hzy₂ (Ne.symm hzx₁) huy₁ hx₁l₁ hy₁l₁ hul₁ hzm' hy₂m' hum'
        have hq'Y : q' ∈ Y := Y.mem_of_line hy₁₂ hy₁ hy₂ hy₁l hy₂l hq'l'
        by_cases hq'x₁ : q' = x₁
        · have hx₁Y : x₁ ∈ Y := hq'x₁ ▸ hq'Y
          have huY : u ∈ Y := Y.mem_of_line hx₁y₁ hx₁Y hy₁ hx₁l₁ hy₁l₁ hul₁
          exact Or.inr (Or.inl (Y.mem_of_line huy₂ huY hy₂ hum' hy₂m' hzm'))
        · exact Or.inr (Or.inr ⟨x₁, hx₁, q', hq'Y, Ne.symm hq'x₁, lac, hx₁l, hq'l, hzl⟩)

/-- Pointwise membership characterization of the join `supOfIsPerp h` of two perpendicular
singular subspaces `X` and `Y`. -/
theorem mem_supOfIsPerp_iff {X Y : SingularSubspace P L} (h : X.IsPerp Y) {z : P} :
    z ∈ supOfIsPerp h ↔
      z ∈ X ∨ z ∈ Y ∨ ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ ∃ l : L, x ∈ l ∧ y ∈ l ∧ z ∈ l := by
  let U : Subspace P L := ⟨joinSet X Y, isSubspace_joinSet h⟩
  have hU_eq : (supOfIsPerp h).toSubspace = U := by
    refine le_antisymm ?_ ?_
    · rw [toSubspace_supOfIsPerp]
      exact sup_le (fun _ hx ↦ Or.inl hx) (fun _ hy ↦ Or.inr (Or.inl hy))
    · rintro w (hw | hw | ⟨x, hx, y, hy, hxy, l, hxl, hyl, hwl⟩)
      · exact le_supOfIsPerp_left h hw
      · exact le_supOfIsPerp_right h hw
      · exact (supOfIsPerp h).mem_of_line hxy (le_supOfIsPerp_left h hx)
          (le_supOfIsPerp_right h hy) hxl hyl hwl
  exact Set.ext_iff.mp (congrArg SetLike.coe hU_eq) z

end JoinAndModularity

/-- Bundled singular subspaces contained in a fixed singular subspace `M`, forming a bounded
modular lattice `[⊥, M]`. -/
structure Sub (M : SingularSubspace P L) where
  /-- Underlying singular subspace. -/
  val : SingularSubspace P L
  /-- Containment in `M`. -/
  le' : val ≤ M

namespace Sub

instance instSetLike (M : SingularSubspace P L) : SetLike (Sub M) P where
  coe X := X.val
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by
      have h' : _ = _ := SetLike.coe_injective h
      subst h'
      rfl

/-- Two elements of `SingularSubspace.Sub M` are equal iff they contain the same points. -/
@[ext] theorem ext {M : SingularSubspace P L} {X Y : Sub M} (h : ∀ x : P, x ∈ X ↔ x ∈ Y) :
    X = Y :=
  SetLike.ext h

theorem val_injective {M : SingularSubspace P L} :
    Function.Injective (Sub.val : Sub M → SingularSubspace P L)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

@[simp] theorem val_inj {M : SingularSubspace P L} {X Y : Sub M} : X.val = Y.val ↔ X = Y :=
  val_injective.eq_iff

@[simp, grind =] theorem mem_val {M : SingularSubspace P L} {X : Sub M} {x : P} :
    x ∈ X.val ↔ x ∈ X := Iff.rfl

instance instPartialOrder (M : SingularSubspace P L) : PartialOrder (Sub M) where
  le X Y := X.val ≤ Y.val
  lt X Y := X.val < Y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := val_injective (le_antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

@[simp, grind =] theorem le_iff {M : SingularSubspace P L} {X Y : Sub M} :
    X ≤ Y ↔ X.val ≤ Y.val := Iff.rfl

@[simp, grind =] theorem lt_iff {M : SingularSubspace P L} {X Y : Sub M} :
    X < Y ↔ X.val < Y.val := Iff.rfl

instance instLattice [IsPolarSpace P L] (M : SingularSubspace P L) : Lattice (Sub M) where
  sup X Y := ⟨supOfIsPerp (M.self_isPerp.mono X.le' Y.le'), supOfIsPerp_le _ X.le' Y.le'⟩
  le_sup_left X Y := le_supOfIsPerp_left (M.self_isPerp.mono X.le' Y.le')
  le_sup_right X Y := le_supOfIsPerp_right (M.self_isPerp.mono X.le' Y.le')
  sup_le X Y _ h₁ h₂ := supOfIsPerp_le (M.self_isPerp.mono X.le' Y.le') h₁ h₂
  inf X Y := ⟨X.val ⊓ Y.val, (inf_le_left : X.val ⊓ Y.val ≤ X.val).trans X.le'⟩
  inf_le_left _ _ _ hx := (SingularSubspace.mem_inf.mp hx).1
  inf_le_right _ _ _ hx := (SingularSubspace.mem_inf.mp hx).2
  le_inf _ _ _ h₁ h₂ _ hx := SingularSubspace.mem_inf.mpr ⟨h₁ hx, h₂ hx⟩

@[simp, grind =] theorem val_sup [IsPolarSpace P L] {M : SingularSubspace P L} {X Y : Sub M} :
    (X ⊔ Y).val = supOfIsPerp (M.self_isPerp.mono X.le' Y.le') := rfl

@[simp, grind =] theorem val_inf [IsPolarSpace P L] {M : SingularSubspace P L} {X Y : Sub M} :
    (X ⊓ Y).val = X.val ⊓ Y.val := rfl

instance instBoundedOrder (M : SingularSubspace P L) : BoundedOrder (Sub M) where
  bot := ⟨⊥, bot_le⟩
  bot_le _ _ hx := (SingularSubspace.mem_bot.mp hx).elim
  top := ⟨M, le_rfl⟩
  le_top X := X.le'

@[simp, grind =] theorem val_bot {M : SingularSubspace P L} : (⊥ : Sub M).val = ⊥ := rfl

@[simp, grind =] theorem val_top {M : SingularSubspace P L} : (⊤ : Sub M).val = M := rfl

/-- Dedekind modular law on singular subspaces contained in `M`. -/
instance instIsModularLattice [IsPolarSpace P L] [HasSingularVeblenYoung P L]
    (M : SingularSubspace P L) : IsModularLattice (Sub M) where
  sup_inf_le_assoc_of_le {X} Y {Z} hXZ p hp := by
    obtain ⟨hp_sup, hpZ⟩ := hp
    rcases (mem_supOfIsPerp_iff (M.self_isPerp.mono X.le' Y.le')).mp hp_sup with
      hpX | hpY | ⟨x, hx, y, hy, hxy, l, hxl, hyl, hpl⟩
    · exact le_sup_left (a := X) (b := Y ⊓ Z) hpX
    · exact le_sup_right (a := X) (b := Y ⊓ Z) ⟨hpY, hpZ⟩
    · by_cases hpx : p = x
      · exact le_sup_left (a := X) (b := Y ⊓ Z) (hpx ▸ hx)
      · have hyZ : y ∈ Z.val := Z.val.mem_of_line (Ne.symm hpx) (hXZ hx) hpZ hxl hpl hyl
        have hyYZ : y ∈ Y ⊓ Z := ⟨hy, hyZ⟩
        have hperp := M.self_isPerp.mono X.le' (Y ⊓ Z).le'
        exact (mem_supOfIsPerp_iff hperp).mpr
          (Or.inr (Or.inr ⟨x, hx, y, hyYZ, hxy, l, hxl, hyl, hpl⟩))

/-- `CovBy` in `SingularSubspace.Sub M` coincides with `CovBy` in `SingularSubspace P L`. -/
theorem covBy_iff_val_covBy {M : SingularSubspace P L} {X Y : Sub M} : X ⋖ Y ↔ X.val ⋖ Y.val := by
  refine ⟨fun ⟨hlt, hcov⟩ ↦ ⟨hlt, fun Z hXZ hZY ↦ ?_⟩,
    fun ⟨hlt, hcov⟩ ↦ ⟨hlt, fun Z hXZ hZY ↦ hcov hXZ hZY⟩⟩
  exact hcov (c := ⟨Z, hZY.le.trans Y.le'⟩) hXZ hZY

end Sub

end SingularSubspace

end VeblenYoungAndProjectivity

end PolarSpace


