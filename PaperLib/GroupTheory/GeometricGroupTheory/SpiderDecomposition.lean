module

public import PaperLib.Algebra.GraphAlgebra.GraphMonoid
public import PaperLib.Combinatorics.Quiver.Noetherian.Decomposition
public import PaperLib.GroupTheory.GeometricGroupTheory.SpiderUnfolding

import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Data.Finset.Max
import TauCeti.Combinatorics.Quiver.BoundedPaths

/-!
# Multi-Spider Decomposition of Sink-Free Rooted Finite Quivers

This module proves the multi-spider decomposition theorem
`Quiver.exists_multiSpider_almostIsomorphic_of_hasNoSinks`: every finite sink-free rooted quiver
`(H, S)` has unfolding tree almost isomorphic to a rooted multi-component spider product
`MultiSpiderGraph G ρ` (`0 < n`, `∀ i, 0 < m i`) whose components `G i` are nonempty, finite,
source-free, sink-free, weakly connected, pairwise non-isomorphic, and satisfy
`IsNonRedundant (DisjointUnionQuiver G)`.

It also exposes bounded-depth unfolding subtree helpers
(`Quiver.almostIsomorphic_unfoldingComplRoot'`, `Quiver.prefixClosed_length_bound`,
`Quiver.finite_unfoldingVertex_length_lt`, `Quiver.path_of_complSubquiver_equiv_reach`) used to
classify almost isomorphisms between spider unfolding trees in
`PaperLib.GroupTheory.GeometricGroupTheory.SpiderClassification`.

## Main declarations

* `Quiver.exists_multiSpider_almostIsomorphic_of_hasNoSinks`
* `Quiver.almostIsomorphic_unfoldingComplRoot'`
* `Quiver.prefixClosed_length_bound`
* `Quiver.finite_unfoldingVertex_length_lt`
* `Quiver.path_of_complSubquiver_equiv_reach`

## Source notes

None.

## References

* Roman Gorazd, *Cocompact unfolding trees*, arXiv:2507.07503 (2025) (source licensed under CC
  BY 4.0).
-/

public section

universe u u₁ u₂ v v₁ v₂ w

namespace Quiver

/-! ### 1. General Almost-Isomorphism, Unfolding Subtree, and Bounded-Path Helpers -/

section SubtreeAndBounded

private def complEmptyEquiv' (T : Type u) [Quiver.{v} T] :
    Quiver.Equiv (ComplSubquiver ((∅ : Finset T) : Set T)) T where
  objEquiv :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  homEquiv := _root_.Equiv.refl _

/-- Root deletion of `UnfoldingVertex R` transfers an isomorphism off `{unfoldingRoot R}` to an
almost isomorphism `AlmostIsomorphic (UnfoldingVertex R) W`. -/
theorem almostIsomorphic_unfoldingComplRoot' {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] (R : V)
    (e : Quiver.Equiv (ComplSubquiver ({unfoldingRoot R} : Set (UnfoldingVertex R))) W) :
    AlmostIsomorphic (UnfoldingVertex R) W := by
  classical
  have hpc : IsPrefixClosed ({unfoldingRoot R} : Finset (UnfoldingVertex R)) := by
    intro a b ⟨f⟩ hb
    rw [Finset.mem_singleton] at hb
    have hlen : (unfoldingRoot R).path.length = (a.path.cons f.down.arrow).length := by
      rw [← hb]; exact congrArg Path.length f.down.eq_cons
    simp at hlen
  have hmem_s {z : UnfoldingVertex R} :
      z ∉ (({unfoldingRoot R} : Finset (UnfoldingVertex R)) : Set (UnfoldingVertex R)) ↔
        z ∉ ({unfoldingRoot R} : Set (UnfoldingVertex R)) := by simp
  let eCompl : Quiver.Equiv
      (ComplSubquiver (({unfoldingRoot R} : Finset (UnfoldingVertex R)) : Set (UnfoldingVertex R)))
      (ComplSubquiver ((∅ : Finset W) : Set W)) :=
    { objEquiv :=
        { toFun := fun p ↦
            (complEmptyEquiv' W).objEquiv.symm (e.objEquiv ⟨p.val, hmem_s.mp p.property⟩)
          invFun := fun q ↦
            let x := e.objEquiv.symm ((complEmptyEquiv' W).objEquiv q)
            ⟨x.val, hmem_s.mpr x.property⟩
          left_inv := fun p ↦ Subtype.ext <| by
            dsimp
            rw [(complEmptyEquiv' W).objEquiv.apply_symm_apply, e.objEquiv.symm_apply_apply]
          right_inv := fun q ↦ Subtype.ext <| by
            dsimp
            rw [e.objEquiv.apply_symm_apply, (complEmptyEquiv' W).objEquiv.symm_apply_apply] }
      homEquiv := fun {p₁ p₂} ↦
        e.homEquiv (a := ⟨p₁.val, hmem_s.mp p₁.property⟩) (b := ⟨p₂.val, hmem_s.mp p₂.property⟩) }
  exact ⟨{unfoldingRoot R}, ∅, hpc, isPrefixClosed_empty, ⟨eCompl⟩⟩

private lemma isPrefixClosed_notMem_of_path {T : Type u} [Quiver.{v} T]
    {K : Finset T} (hK : IsPrefixClosed K) :
    ∀ {a b : T} (_ : Path a b), a ∉ K → b ∉ K
  | _, _, .nil, ha => ha
  | _, _, .cons p e, ha => fun hb ↦ isPrefixClosed_notMem_of_path hK p ha (hK ⟨e⟩ hb)

private lemma isPrefixClosed_mem_of_path {T : Type u} [Quiver.{v} T]
    {K : Finset T} (hK : IsPrefixClosed K) {a b : T} (p : Path a b) (hb : b ∈ K) : a ∈ K :=
  by_contra fun ha ↦ isPrefixClosed_notMem_of_path hK p ha hb

/-- Every finset of unfolding vertices admits a uniform strict upper bound on path lengths. -/
theorem prefixClosed_length_bound {V : Type u} [Quiver.{v} V] {R : V}
    (K : Finset (UnfoldingVertex R)) :
    ∃ N : ℕ, ∀ p ∈ K, p.path.length < N := by
  by_cases hne : K.Nonempty
  · exact ⟨K.sup' hne (fun p ↦ p.path.length) + 1,
      fun p hp ↦ Nat.lt_succ_of_le (Finset.le_sup' (fun p : UnfoldingVertex R ↦ p.path.length) hp)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, fun p hp ↦ by simp [hne] at hp⟩

/-- In a finite quiver with finite hom-types, the set of rooted paths of length strictly less than
`N` is finite. -/
theorem finite_unfoldingVertex_length_lt {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] (R : V) (N : ℕ) :
    { p : UnfoldingVertex R | p.path.length < N }.Finite := by
  have hfin := TauCeti.Quiver.finite_setOf_length_lt (V := V) N
  let f : UnfoldingVertex R → Σ a b : V, Path a b := fun p ↦ ⟨R, p.target, p.path⟩
  refine Set.Finite.of_finite_image (f := f) (hfin.subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩; exact hp
  · intro p₁ _ p₂ _ h
    rcases p₁ with ⟨t₁, π₁⟩; rcases p₂ with ⟨t₂, π₂⟩
    dsimp [f] at h
    have h2 : (⟨t₁, π₁⟩ : Σ b : V, Path R b) = ⟨t₂, π₂⟩ :=
      eq_of_heq (Sigma.ext_iff.mp h).2
    have ht : t₁ = t₂ := congrArg Sigma.fst h2
    have hp : π₁ ≍ π₂ := (Sigma.ext_iff.mp h2).2
    exact UnfoldingVertex.ext ht hp

private def unfoldingAppend {V : Type u} [Quiver.{v} V] {R : V}
    (p : UnfoldingVertex R) (q : UnfoldingVertex p.target) : UnfoldingVertex R :=
  ⟨q.target, p.path.comp q.path⟩

private lemma unfoldingAppend_inj {V : Type u} [Quiver.{v} V] {R : V}
    (p : UnfoldingVertex R) : Function.Injective (unfoldingAppend p) := by
  rintro ⟨t₁, π₁⟩ ⟨t₂, π₂⟩ h
  have ht : t₁ = t₂ := congrArg UnfoldingVertex.target h
  have hp : p.path.comp π₁ ≍ p.path.comp π₂ := (UnfoldingVertex.mk.injEq _ _ _ _).mp h |>.2
  rcases ht with rfl
  exact UnfoldingVertex.ext rfl (heq_of_eq (Path.comp_injective_right p.path (eq_of_heq hp)))

private def pathOfUnfoldingPath {V : Type u} [Quiver.{v} V] {R : V} :
    ∀ {a b : UnfoldingVertex R}, Path a b → Σ' q : Path a.target b.target, b.path = a.path.comp q
  | _, _, .nil => ⟨.nil, (Path.comp_nil _).symm⟩
  | _, _, .cons π e =>
    let ⟨q₀, hq₀⟩ := pathOfUnfoldingPath π
    ⟨q₀.cons e.down.arrow, by rw [e.down.eq_cons, hq₀, Path.comp_cons]⟩

private def unfoldingPathOfBasePath {V : Type u} [Quiver.{v} V] {R : V}
    (p : UnfoldingVertex R) :
    ∀ {z : V} (q : Path p.target z), Path p ⟨z, p.path.comp q⟩
  | _, .nil => .nil
  | _, .cons q₀ e => (unfoldingPathOfBasePath p q₀).cons (ULift.up ⟨e, by rw [Path.comp_cons]⟩)

private def unfoldingComplEquivCone {V : Type u} [Quiver.{v} V] {R : V}
    {K : Finset (UnfoldingVertex R)} (hK : IsPrefixClosed K)
    (p : ComplSubquiver (K : Set (UnfoldingVertex R)))
    (q₀ : UnfoldingVertex p.val.target) :
    ComplSubquiver (K : Set (UnfoldingVertex R)) :=
  ⟨unfoldingAppend p.val q₀,
    isPrefixClosed_notMem_of_path hK (unfoldingPathOfBasePath p.val q₀.path) p.property⟩

private def complPathOfBasePath {V : Type u} [Quiver.{v} V] {R : V}
    {K : Finset (UnfoldingVertex R)} (hK : IsPrefixClosed K)
    (p : ComplSubquiver (K : Set (UnfoldingVertex R))) :
    ∀ {zt : V} (q₀ : Path p.val.target zt),
      Path p (unfoldingComplEquivCone hK p ⟨zt, q₀⟩)
  | _, .nil => .nil
  | _, .cons π₀ e =>
    (complPathOfBasePath hK p π₀).cons
      (ULift.up ⟨e, by simp [unfoldingComplEquivCone, unfoldingAppend]⟩)

private lemma exists_reachable_complSubquiver_iff {V : Type u} [Quiver.{v} V] {R : V}
    {K : Finset (UnfoldingVertex R)} (hK : IsPrefixClosed K)
    (p : ComplSubquiver (K : Set (UnfoldingVertex R))) (x : UnfoldingVertex R) :
    (∃ hx : x ∉ (K : Set (UnfoldingVertex R)), Nonempty (Path p ⟨x, hx⟩)) ↔
      ∃ q₀ : UnfoldingVertex p.val.target, unfoldingAppend p.val q₀ = x := by
  constructor
  · rintro ⟨hx, ⟨π⟩⟩
    obtain ⟨q₀, hq₀⟩ := pathOfUnfoldingPath ((ComplSubquiver.incl _).mapPath π)
    exact ⟨⟨x.target, q₀⟩, UnfoldingVertex.ext rfl (heq_of_eq hq₀.symm)⟩
  · rintro ⟨⟨zt, q₀⟩, rfl⟩
    exact ⟨isPrefixClosed_notMem_of_path hK (unfoldingPathOfBasePath p.val q₀) p.property,
      ⟨complPathOfBasePath hK p q₀⟩⟩

private abbrev ReachCone {T : Type u} [Quiver.{v} T] (p : T) : Type u :=
  { z : T // Nonempty (Path p z) }

private instance instQuiverReachCone {T : Type u} [Quiver.{v} T] (p : T) :
    Quiver.{v} (ReachCone p) where
  Hom a b := a.val ⟶ b.val

private noncomputable def mkReachConeEquiv {V : Type u} [Quiver.{v} V] {R : V}
    {K : Finset (UnfoldingVertex R)}
    (hK : IsPrefixClosed K) (p₀ : ComplSubquiver (K : Set (UnfoldingVertex R))) :
    RootedEquiv (UnfoldingVertex p₀.val.target) (unfoldingRoot p₀.val.target)
      (ReachCone p₀) ⟨p₀, ⟨.nil⟩⟩ :=
  let toF (q : UnfoldingVertex p₀.val.target) : ReachCone p₀ :=
    ⟨unfoldingComplEquivCone hK p₀ q,
      ((exists_reachable_complSubquiver_iff hK p₀ (unfoldingAppend p₀.val q)).mpr ⟨q, rfl⟩).2⟩
  have hbij : Function.Bijective toF :=
    ⟨fun q₁ q₂ h ↦ unfoldingAppend_inj p₀.val (congrArg (fun x ↦ x.val.val) h),
      fun ⟨z, hz⟩ ↦
        let ⟨q, hq⟩ := (exists_reachable_complSubquiver_iff hK p₀ z.val).mp ⟨z.property, hz⟩
        ⟨q, Subtype.ext (Subtype.ext hq)⟩⟩
  let eqObj := _root_.Equiv.ofBijective toF hbij
  { objEquiv := eqObj
    homEquiv := fun {q₁ q₂} ↦
      ⟨fun f ↦ ULift.up ⟨f.down.arrow, by
          change p₀.val.path.comp q₂.path = (p₀.val.path.comp q₁.path).cons f.down.arrow
          rw [f.down.eq_cons, Path.comp_cons]⟩,
        fun g ↦
          let arr : q₁.target ⟶ q₂.target := g.down.arrow
          have hcons : p₀.val.path.comp q₂.path = (p₀.val.path.comp q₁.path).cons arr :=
            g.down.eq_cons
          have hq : q₂.path = q₁.path.cons arr :=
            Path.comp_injective_right p₀.val.path (by rw [Path.comp_cons]; exact hcons)
          ULift.up ⟨arr, hq⟩,
        fun _ ↦ by apply _root_.ULift.ext; apply UnfoldingHom.ext; rfl,
        fun _ ↦ by apply _root_.ULift.ext; apply UnfoldingHom.ext; rfl⟩
    map_root := Subtype.ext (Subtype.ext (UnfoldingVertex.ext rfl (heq_of_eq (Path.comp_nil _)))) }

/-- Any isomorphism between prefix-closed complements of two unfolding trees induces rooted
unfolding-tree isomorphisms between corresponding target vertices. -/
theorem path_of_complSubquiver_equiv_reach {V₁ : Type u₁} {V₂ : Type u₂}
    [Quiver.{v₁} V₁] [Quiver.{v₂} V₂] {R₁ : V₁} {R₂ : V₂}
    {K₁ : Finset (UnfoldingVertex R₁)} {K₂ : Finset (UnfoldingVertex R₂)}
    (hK₁ : IsPrefixClosed K₁) (hK₂ : IsPrefixClosed K₂)
    (φ : Quiver.Equiv (ComplSubquiver (K₁ : Set (UnfoldingVertex R₁)))
      (ComplSubquiver (K₂ : Set (UnfoldingVertex R₂))))
    (p : ComplSubquiver (K₁ : Set (UnfoldingVertex R₁))) :
    Nonempty (RootedEquiv (UnfoldingVertex p.val.target) (unfoldingRoot p.val.target)
      (UnfoldingVertex (φ.objEquiv p).val.target) (unfoldingRoot (φ.objEquiv p).val.target)) := by
  classical
  let mid : RootedEquiv (ReachCone p) ⟨p, ⟨.nil⟩⟩
      (ReachCone (φ.objEquiv p)) ⟨φ.objEquiv p, ⟨.nil⟩⟩ :=
    { objEquiv :=
        { toFun := fun z ↦ ⟨φ.objEquiv z.val, ⟨φ.toPrefunctor.mapPath z.property.some⟩⟩
          invFun := fun w ↦
            ⟨φ.objEquiv.symm w.val,
              ⟨Path.cast (φ.objEquiv.symm_apply_apply p) rfl
                (φ.symm.toPrefunctor.mapPath w.property.some)⟩⟩
          left_inv := fun z ↦ Subtype.ext (φ.objEquiv.symm_apply_apply z.val)
          right_inv := fun w ↦ Subtype.ext (φ.objEquiv.apply_symm_apply w.val) }
      homEquiv := fun {_ _} ↦ φ.homEquiv
      map_root := rfl }
  exact ⟨((mkReachConeEquiv hK₁ p).trans mid).trans (mkReachConeEquiv hK₂ (φ.objEquiv p)).symm⟩

private lemma exists_cycle_decomposition {V : Type u} [Quiver.{v} V] [Fintype V] :
    ∀ {a b : V} (p : Path a b), Fintype.card V ≤ p.length →
      ∃ (c : V) (p₁ : Path a c) (q : Path c c) (p₂ : Path c b),
        p = (p₁.comp q).comp p₂ ∧ 0 < q.length := by
  intro a b p hp
  have hlen : Fintype.card V < p.vertices.length := by rw [Path.vertices_length]; omega
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij_ne, hij_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin p.vertices.length ↦ p.vertices[k])
      (by simpa using hlen)
  have hij : i < j ∨ j < i := Nat.lt_or_gt.mp (fun h ↦ hij_ne (Fin.ext h))
  suffices hlt : ∀ {i₀ j₀ : ℕ} (hi₀ : i₀ < p.vertices.length) (hj₀ : j₀ < p.vertices.length),
      i₀ < j₀ → p.vertices[i₀] = p.vertices[j₀] →
      ∃ (c : V) (p₁ : Path a c) (q : Path c c) (p₂ : Path c b),
        p = (p₁.comp q).comp p₂ ∧ 0 < q.length by
    rcases hij with h1 | h2
    · exact hlt hi hj h1 hij_eq
    · exact hlt hj hi h2 hij_eq.symm
  intro i₀ j₀ hi₀ hj₀ hlt heqv
  obtain ⟨c, p₁, r, hp_eq, hp₁_len, hc_eq⟩ := p.exists_eq_comp_and_length_eq_of_lt_length i₀ hi₀
  have hle_j : j₀ - i₀ ≤ r.length := by
    have h1 := congrArg Path.length hp_eq
    rw [Path.length_comp, hp₁_len] at h1
    rw [Path.vertices_length] at hj₀
    omega
  obtain ⟨d, q₀, p₂, hr_eq, hq₀_len⟩ := r.exists_eq_comp_of_le_length hle_j
  have hd_eq : d = c := by
    have hv : p.vertices[j₀] = d := by
      have hsub : j₀ - i₀ < r.vertices.length := by rw [Path.vertices_length]; omega
      have hcomp_v : p.vertices = p₁.vertices.dropLast ++ r.vertices := by
        rw [hp_eq, Path.vertices_comp]
      have hd1 : r.vertices[j₀ - i₀] = d := by
        have hlen_drop : q₀.vertices.dropLast.length = q₀.length := by simp
        have hr_v : r.vertices = q₀.vertices.dropLast ++ p₂.vertices := by
          rw [hr_eq, Path.vertices_comp]
        have hidx1 : j₀ - i₀ < (q₀.vertices.dropLast ++ p₂.vertices).length := by
          rw [← hr_v]; exact hsub
        have hidx2 : j₀ - i₀ - q₀.vertices.dropLast.length < p₂.vertices.length := by
          rw [hlen_drop, hq₀_len, Nat.sub_self]; simp
        have he1 : r.vertices[j₀ - i₀] = (q₀.vertices.dropLast ++ p₂.vertices)[j₀ - i₀] := by
          simp_rw [hr_v]
        have he2 : (q₀.vertices.dropLast ++ p₂.vertices)[j₀ - i₀] =
            p₂.vertices[j₀ - i₀ - q₀.vertices.dropLast.length] :=
          List.getElem_append_right (by omega)
        have he3 : p₂.vertices[j₀ - i₀ - q₀.vertices.dropLast.length] = p₂.vertices[0] := by
          simp [hlen_drop, hq₀_len]
        exact he1.trans (he2.trans (he3.trans (Path.getElem_vertices_zero p₂)))
      have hpd : p₁.vertices.dropLast.length = i₀ := by simp [hp₁_len]
      have hidx_tot : j₀ < (p₁.vertices.dropLast ++ r.vertices).length := by
        rw [← hcomp_v]; exact hj₀
      have he1 : p.vertices[j₀] = (p₁.vertices.dropLast ++ r.vertices)[j₀] := by
        simp_rw [hcomp_v]
      have he2 : (p₁.vertices.dropLast ++ r.vertices)[j₀] = r.vertices[j₀ - i₀] := by
        simpa [hpd] using List.getElem_append_right (by omega : p₁.vertices.dropLast.length ≤ j₀)
      exact he1.trans (he2.trans hd1)
    exact (hv.symm.trans heqv.symm).trans hc_eq.symm
  subst hd_eq
  exact ⟨d, p₁, q₀, p₂, by rw [hp_eq, hr_eq, Path.comp_assoc], by omega⟩

end SubtreeAndBounded

/-! ### 2. Multi-Spider Decomposition of Sink-Free Rooted Finite Quivers -/

section SpiderDecompositionTheorem

private structure RecVert (H : Type u) [Quiver.{v} H] : Type u where
  val : H
  has_cycle : ∃ c : H, (∃ q : Path c c, 0 < q.length) ∧ Nonempty (Path c val)

@[reducible] private instance instQuiverRecVert (H : Type u) [Quiver.{v} H] :
    Quiver.{v} (RecVert H) where
  Hom a b := a.val ⟶ b.val

private instance instFiniteRecVert (H : Type u) [Quiver.{v} H] [Finite H] : Finite (RecVert H) :=
  Finite.of_injective RecVert.val fun a b h ↦ by cases a; cases b; congr

private instance instFiniteHomRecVert (H : Type u) [Quiver.{v} H] [∀ a b : H, Finite (a ⟶ b)]
    (a b : RecVert H) : Finite (a ⟶ b) := ‹∀ x y : H, Finite (x ⟶ y)› a.val b.val

private lemma recVert_step {H : Type u} [Quiver.{v} H] {a b : H} (e : a ⟶ b)
    (ha : ∃ c : H, (∃ q : Path c c, 0 < q.length) ∧ Nonempty (Path c a)) :
    ∃ c : H, (∃ q : Path c c, 0 < q.length) ∧ Nonempty (Path c b) :=
  let ⟨c, hq, ⟨p⟩⟩ := ha; ⟨c, hq, ⟨p.cons e⟩⟩

private lemma recVert_of_path_ge_card {H : Type u} [Quiver.{v} H] [Fintype H]
    {a b : H} (p : Path a b) (hp : Fintype.card H ≤ p.length) :
    ∃ c : H, (∃ q : Path c c, 0 < q.length) ∧ Nonempty (Path c b) := by
  obtain ⟨c, _, q, p₂, _, hq⟩ := exists_cycle_decomposition p hp
  exact ⟨c, ⟨q, hq⟩, ⟨p₂⟩⟩

private lemma path_long_of_hasNoSinks {H : Type u} [Quiver.{v} H] (hNS : HasNoSinks H) :
    ∀ (n : ℕ) (a : H), ∃ (b : H) (p : Path a b), p.length = n
  | 0, a => ⟨a, .nil, rfl⟩
  | n + 1, a => by
    obtain ⟨b, p, hp⟩ := path_long_of_hasNoSinks hNS n a
    obtain ⟨⟨c, e⟩⟩ := (hasNoSinks_iff_nonempty_star H).mp hNS b
    exact ⟨c, p.cons e, by simp [hp]⟩

private lemma nonempty_recVert_of_hasNoSinks {H : Type u} [Quiver.{v} H] [Finite H]
    (hNS : HasNoSinks H) (S : H) : Nonempty (RecVert H) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  obtain ⟨b, p, hp⟩ := path_long_of_hasNoSinks hNS (Fintype.card H) S
  exact ⟨⟨b, recVert_of_path_ge_card p (by omega)⟩⟩

private lemma hasNoSinks_recVert {H : Type u} [Quiver.{v} H] (hNS : HasNoSinks H) :
    HasNoSinks (RecVert H) :=
  (hasNoSinks_iff_nonempty_star _).mpr fun ⟨a, ha⟩ ↦
    let ⟨⟨b, e⟩⟩ := (hasNoSinks_iff_nonempty_star H).mp hNS a
    ⟨⟨⟨b, recVert_step e ha⟩, e⟩⟩

private lemma isSourceFree_recVert {H : Type u} [Quiver.{v} H] : IsSourceFree (RecVert H) := by
  rintro ⟨v, ⟨c, ⟨q, hq⟩, ⟨p⟩⟩⟩
  have hlen : 0 < (q.comp p).length := by rw [Path.length_comp]; omega
  cases hcp : q.comp p with
  | nil => rw [hcp] at hlen; simp at hlen
  | cons q₀ e =>
    have hb : ∃ c' : H, (∃ r : Path c' c', 0 < r.length) ∧ Nonempty (Path c' _) :=
      ⟨c, ⟨q, hq⟩, ⟨q₀⟩⟩
    exact ⟨⟨⟨_, hb⟩, e⟩⟩

private lemma recVert_reach_of_path {H : Type u} [Quiver.{v} H] :
    ∀ {a b : H}, Path a b →
      ∀ (ha : ∃ c : H, (∃ r : Path c c, 0 < r.length) ∧ Nonempty (Path c a))
        (hb : ∃ c : H, (∃ r : Path c c, 0 < r.length) ∧ Nonempty (Path c b)),
        Nonempty (Path (⟨a, ha⟩ : RecVert H) ⟨b, hb⟩)
  | _, _, .nil, _, _ => ⟨.nil⟩
  | a, b, .cons (b := mid) q e, ha, hc => by
    have hmid : ∀ {y : H}, Path a y →
        ∃ c' : H, (∃ r : Path c' c', 0 < r.length) ∧ Nonempty (Path c' y) := by
      intro y q'
      induction q' with
      | nil => exact ha
      | cons _ e' ih => exact recVert_step e' ih
    have hb : ∃ c' : H, (∃ r : Path c' c', 0 < r.length) ∧ Nonempty (Path c' mid) := hmid q
    obtain ⟨π⟩ := recVert_reach_of_path q ha hb
    exact ⟨π.cons (e : (⟨mid, hb⟩ : RecVert H) ⟶ ⟨b, hc⟩)⟩

private noncomputable def unfoldingEquivRecVert {H : Type u} [Quiver.{v} H] (a : RecVert H) :
    RootedEquiv (UnfoldingVertex a) (unfoldingRoot a)
      (UnfoldingVertex a.val) (unfoldingRoot a.val) :=
  unfoldingEquivOfStarBij
    ({ obj := RecVert.val, map := fun e ↦ e } : RecVert H ⥤q H)
    (fun x ↦ ⟨fun ⟨⟨y₁, hy₁⟩, e₁⟩ ⟨⟨y₂, hy₂⟩, e₂⟩ h ↦ by
      obtain ⟨rfl, he⟩ := Sigma.mk.inj h
      obtain rfl := eq_of_heq he; rfl,
      fun ⟨y, e⟩ ↦ ⟨⟨⟨y, recVert_step e x.has_cycle⟩, e⟩, rfl⟩⟩) a

private structure SmallNecQuot {V : Type u} [Quiver.{v} V]
    (rel : NonEdgeCollapsingRel V) : Type u where
  val : NecQuotient rel

@[reducible] private noncomputable instance instQuiverSmallNecQuot {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Star u)] (rel : NonEdgeCollapsingRel V) :
    Quiver.{v} (SmallNecQuot rel) where
  Hom x y := by
    classical
    let _ : Fintype (x.val ⟶ y.val) := Fintype.ofFinite (x.val ⟶ y.val)
    exact ULift.{v} (Fin (Fintype.card (x.val ⟶ y.val)))

private instance instFiniteSmallNecQuot {V : Type u} [Quiver.{v} V] [Finite V]
    (rel : NonEdgeCollapsingRel V) : Finite (SmallNecQuot rel) :=
  Finite.of_equiv (NecQuotient rel)
    { toFun := SmallNecQuot.mk
      invFun := SmallNecQuot.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private instance instFiniteHomSmallNecQuot {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Star u)] (rel : NonEdgeCollapsingRel V)
    (x y : SmallNecQuot rel) : Finite (x ⟶ y) := by
  classical
  change Finite (ULift.{v} (Fin (Fintype.card (x.val ⟶ y.val))))
  exact inferInstance

private noncomputable def smallNecQuotEquiv {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Star u)] (rel : NonEdgeCollapsingRel V) :
    Quiver.Equiv (SmallNecQuot rel) (NecQuotient rel) := by
  classical
  refine ⟨⟨SmallNecQuot.val, SmallNecQuot.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {x y} ↦ ?_⟩
  let _ : Fintype (x.val ⟶ y.val) := Fintype.ofFinite (x.val ⟶ y.val)
  exact _root_.Equiv.ulift.trans (Fintype.equivFin (x.val ⟶ y.val)).symm

private noncomputable instance instFiniteStarSmallNecQuot {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Star u)] (rel : NonEdgeCollapsingRel V) (x : SmallNecQuot rel) :
    Finite (Star x) := by
  let e : Star x ≃ Star x.val :=
    { toFun := fun s ↦ ⟨s.1.val, (smallNecQuotEquiv rel).homEquiv s.2⟩
      invFun := fun t ↦ ⟨SmallNecQuot.mk t.1, (smallNecQuotEquiv rel).homEquiv.symm t.2⟩
      left_inv := fun ⟨⟨_⟩, α⟩ ↦
        Sigma.ext rfl (heq_of_eq ((smallNecQuotEquiv rel).homEquiv.left_inv α))
      right_inv := fun ⟨_, β⟩ ↦
        Sigma.ext rfl (heq_of_eq ((smallNecQuotEquiv rel).homEquiv.right_inv β)) }
  exact Finite.of_equiv (Star x.val) e.symm

private structure CompSub {V : Type u} [Quiver.{v} V]
    (C : WeaklyConnectedComponent V) : Type u where
  val : V
  mem : WeaklyConnectedComponent.mk val = C

@[reducible] private instance instQuiverCompSub {V : Type u} [Quiver.{v} V]
    (C : WeaklyConnectedComponent V) : Quiver.{v} (CompSub C) where
  Hom a b := a.val ⟶ b.val

private instance instFiniteCompSub {V : Type u} [Quiver.{v} V] [Finite V]
    (C : WeaklyConnectedComponent V) : Finite (CompSub C) :=
  Finite.of_injective CompSub.val fun a b h ↦ by cases a; cases b; congr

private instance instFiniteHomCompSub {V : Type u} [Quiver.{v} V] [∀ a b : V, Finite (a ⟶ b)]
    (C : WeaklyConnectedComponent V) (a b : CompSub C) : Finite (a ⟶ b) :=
  ‹∀ x y : V, Finite (x ⟶ y)› a.val b.val

private noncomputable def compSubStarEquiv {V : Type u} [Quiver.{v} V]
    (C : WeaklyConnectedComponent V) (a : CompSub C) : Star a ≃ Star a.val where
  toFun s := ⟨s.1.val, s.2⟩
  invFun t := ⟨⟨t.1, (TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom t.2).symm.trans
    a.mem⟩, t.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private theorem compSubHasNoSinks {V : Type u} [Quiver.{v} V]
    (hNS : HasNoSinks V) (C : WeaklyConnectedComponent V) : HasNoSinks (CompSub C) :=
  (hasNoSinks_iff_nonempty_star _).mpr fun a ↦
    ⟨(compSubStarEquiv C a).symm ((hasNoSinks_iff_nonempty_star V).mp hNS a.val).some⟩

private theorem compSubIsSourceFree {V : Type u} [Quiver.{v} V]
    (hSrc : IsSourceFree V) (C : WeaklyConnectedComponent V) : IsSourceFree (CompSub C) :=
  fun a ↦
    let ⟨u, e⟩ := (hSrc a.val).some
    ⟨⟨⟨u, (TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom e).trans a.mem⟩, e⟩⟩

private theorem compSubOfSymmetrifyPath {V : Type u} [Quiver.{v} V]
    (C : WeaklyConnectedComponent V) {x y : V} (p : @Path (Symmetrify V) _ x y)
    (hx : WeaklyConnectedComponent.mk x = C) (hy : WeaklyConnectedComponent.mk y = C) :
    Nonempty (@Path (Symmetrify (CompSub C)) _ ⟨x, hx⟩ ⟨y, hy⟩) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | @cons mid z q e ih =>
    have hmid : WeaklyConnectedComponent.mk mid = C := by
      rcases e with f | f
      · exact (TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom f).trans hy
      · exact (TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom f).symm.trans hy
    obtain ⟨π⟩ := ih hmid
    exact ⟨π.cons (e : @Quiver.Hom (Symmetrify (CompSub C)) _ ⟨mid, hmid⟩ ⟨z, hy⟩)⟩

private lemma subsingleton_wcc_compSub {V : Type u} [Quiver.{v} V]
    (C : WeaklyConnectedComponent V) : Subsingleton (WeaklyConnectedComponent (CompSub C)) := by
  refine ⟨fun x y ↦ ?_⟩
  rcases Quotient.exists_rep x with ⟨⟨a, ha⟩, rfl⟩
  rcases Quotient.exists_rep y with ⟨⟨b, hb⟩, rfl⟩
  obtain ⟨p⟩ := (WeaklyConnectedComponent.eq a b).mp (ha.trans hb.symm)
  exact (WeaklyConnectedComponent.eq (⟨a, ha⟩ : CompSub C) ⟨b, hb⟩).mpr
    (compSubOfSymmetrifyPath C p ha hb)

private def compSubHomTransport {V : Type u} [Quiver.{v} V]
    {C₁ C₂ : WeaklyConnectedComponent V} (h : C₁ = C₂)
    (x : CompSub C₁) (y : CompSub C₂) :
    ((h ▸ x : CompSub C₂) ⟶ y) ≃ (x.val ⟶ y.val) := by
  subst h; exact _root_.Equiv.refl _

private noncomputable def smallNecQuotDecompEquiv {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Star u)] (rel : NonEdgeCollapsingRel V) :
    Quiver.Equiv (SmallNecQuot rel)
      (DisjointUnionQuiver (fun C : WeaklyConnectedComponent (SmallNecQuot rel) ↦ CompSub C)) :=
  { objEquiv :=
      { toFun := fun x ↦ ⟨WeaklyConnectedComponent.mk x, ⟨x, rfl⟩⟩
        invFun := fun p ↦ p.val.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨C, ⟨x, hx⟩⟩ ↦ by subst hx; rfl }
    homEquiv := fun {x y} ↦
      { toFun := fun e ↦
          let h : WeaklyConnectedComponent.mk x = WeaklyConnectedComponent.mk y :=
            TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom e
          ⟨h, (compSubHomTransport h ⟨x, rfl⟩ ⟨y, rfl⟩).symm e⟩
        invFun := fun ⟨h, e⟩ ↦ compSubHomTransport h ⟨x, rfl⟩ ⟨y, rfl⟩ e
        left_inv := fun e ↦ (compSubHomTransport _ ⟨x, rfl⟩ ⟨y, rfl⟩).apply_symm_apply e
        right_inv := fun ⟨h, e⟩ ↦ PSigma.ext rfl (heq_of_eq
          ((compSubHomTransport h ⟨x, rfl⟩ ⟨y, rfl⟩).symm_apply_apply e)) } }

private def multiSpiderCompPath {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) (i : Fin n) {a : G i} :
    ∀ {b : G i}, Path a b → Path (MultiSpiderGraph.comp i a : MultiSpiderGraph G ρ) (.comp i b)
  | _, .nil => .nil
  | _, .cons q e => (multiSpiderCompPath ρ i q).cons ⟨rfl, e⟩

private lemma rooted_multiSpider_of_hasNoSinks {n : ℕ}
    {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i)
    (hreach : ∀ (i : Fin n) (x : G i), ∃ j : Fin (m i), Nonempty (Path (ρ i j) x)) :
    RootedConnected (MultiSpiderGraph.root : MultiSpiderGraph G ρ) :=
  ⟨fun
    | .root => ⟨.nil⟩
    | .comp i x =>
      let ⟨j, ⟨π⟩⟩ := hreach i x
      let e₀ : (MultiSpiderGraph.root : MultiSpiderGraph G ρ) ⟶ .comp i (ρ i j) :=
        ULift.up ⟨j, rfl⟩
      ⟨e₀.toPath.comp (multiSpiderCompPath ρ i π)⟩⟩

private def splitPathAt {V : Type u} [Quiver.{v} V] {a : V} (N : ℕ) :
    ∀ {b : V} (p : Path a b), N ≤ p.length →
      Σ' (c : V) (p₁ : Path a c) (p₂ : Path c b), p = p₁.comp p₂ ∧ p₁.length = N
  | _, .nil, hN =>
    ⟨_, .nil, .nil, rfl, (Nat.le_zero.mp hN).symm⟩
  | b, .cons p₀ e, hN =>
    if hlt : N ≤ p₀.length then
      let ⟨c, p₁, p₂, hcomp, hlen⟩ := splitPathAt N p₀ hlt
      ⟨c, p₁, p₂.cons e, by rw [Path.comp_cons, ← hcomp], hlen⟩
    else
      have hlen : (p₀.cons e).length = N := by simp only [Path.length_cons] at hN ⊢; omega
      ⟨b, p₀.cons e, .nil, rfl, hlen⟩

private def path_take_eq_of_comp {V : Type u} [Quiver.{v} V] {a c : V} :
    ∀ {b₁ : V} {q₁ : Path b₁ c} {b₂ : V} {q₂ : Path b₂ c}
      {p₁ : Path a b₁} {p₂ : Path a b₂},
      p₁.comp q₁ = p₂.comp q₂ → p₁.length = p₂.length →
      Σ' h : b₁ = b₂, h ▸ p₁ = p₂
  | b₁, .nil, b₂, q₂, p₁, p₂, hcomp, hlen => by
    cases q₂ with
    | nil => exact ⟨rfl, by simpa using hcomp⟩
    | cons _ _ =>
      have hl := congrArg Path.length hcomp
      simp only [Path.comp_nil, Path.length_comp, Path.length_cons] at hl
      omega
  | b₁, .cons (b := m) q₁' e₁, b₂, q₂, p₁, p₂, hcomp, hlen => by
    cases q₂ with
    | nil =>
      have hl := congrArg Path.length hcomp
      simp only [Path.comp_nil, Path.length_comp, Path.length_cons] at hl
      omega
    | @cons m₂ _ q₂' e₂ =>
      have hcomp' : (p₁.comp q₁').cons e₁ = (p₂.comp q₂').cons e₂ := by
        simpa [Path.comp_cons] using hcomp
      have hm : m = m₂ := Path.obj_eq_of_cons_eq_cons hcomp'
      have hq : p₁.comp q₁' ≍ p₂.comp q₂' := Path.heq_of_cons_eq_cons hcomp'
      subst hm
      exact path_take_eq_of_comp (eq_of_heq hq) hlen

private lemma unfoldingCompl_len_ge {H : Type u} [Quiver.{v} H] {S : H}
    {N : ℕ} {K : Finset (UnfoldingVertex S)}
    (hK : ∀ p : UnfoldingVertex S, p ∈ K ↔ p.path.length < N)
    (p : ComplSubquiver (K : Set (UnfoldingVertex S))) : N ≤ p.val.path.length := by
  by_contra hlt
  apply p.property
  rw [Finset.mem_coe, hK]
  exact Nat.lt_of_not_le hlt

private def splitCompl {H : Type u} [Quiver.{v} H] {S : H}
    (N : ℕ) {K Fr : Finset (UnfoldingVertex S)}
    (hK : ∀ p : UnfoldingVertex S, p ∈ K ↔ p.path.length < N)
    (hFr : ∀ p : UnfoldingVertex S, p ∈ Fr ↔ p.path.length = N)
    (p : ComplSubquiver (K : Set (UnfoldingVertex S))) :
    Σ' (q : Fr) (r : Path q.val.target p.val.target), p.val.path = q.val.path.comp r :=
  let s := splitPathAt N p.val.path (unfoldingCompl_len_ge hK p)
  ⟨⟨⟨s.1, s.2.1⟩, (hFr ⟨s.1, s.2.1⟩).mpr s.2.2.2.2⟩, s.2.2.1, s.2.2.2.1⟩

private def splitCompl_uniq {H : Type u} [Quiver.{v} H] {S : H}
    {N : ℕ} {Fr : Finset (UnfoldingVertex S)}
    (hFr : ∀ p : UnfoldingVertex S, p ∈ Fr ↔ p.path.length = N)
    {t : H} {a₁ a₂ : Fr} {r₁ : Path a₁.val.target t} {r₂ : Path a₂.val.target t}
    (heq : a₁.val.path.comp r₁ = a₂.val.path.comp r₂) :
    Σ' h : a₁ = a₂, (h ▸ (⟨t, r₁⟩ : UnfoldingVertex a₁.val.target)) = ⟨t, r₂⟩ := by
  obtain ⟨ht, hp⟩ :=
    path_take_eq_of_comp heq
      (((hFr a₁.val).mp a₁.property).trans ((hFr a₂.val).mp a₂.property).symm)
  rcases a₁ with ⟨⟨t₁, p₁⟩, ha₁⟩; rcases a₂ with ⟨⟨t₂, p₂⟩, ha₂⟩
  dsimp at ht hp; subst ht
  have hp' : p₁ = p₂ := by simpa using hp
  subst hp'
  have hr : r₁ = r₂ := Path.comp_injective_right p₁ heq
  subst hr
  exact ⟨rfl, rfl⟩

private def unfoldingComplLtFwdHom {H : Type u} [Quiver.{v} H] (S : H)
    (N : ℕ) (K : Finset (UnfoldingVertex S))
    (hK : ∀ p : UnfoldingVertex S, p ∈ K ↔ p.path.length < N)
    (Fr : Finset (UnfoldingVertex S))
    (hFr : ∀ p : UnfoldingVertex S, p ∈ Fr ↔ p.path.length = N)
    {p₁ p₂ : ComplSubquiver (K : Set (UnfoldingVertex S))} (e : p₁ ⟶ p₂) :
    (⟨(splitCompl N hK hFr p₁).1, ⟨p₁.val.target, (splitCompl N hK hFr p₁).2.1⟩⟩ :
      UnfoldingForest (fun p : Fr ↦ p.val.target)) ⟶
      ⟨(splitCompl N hK hFr p₂).1, ⟨p₂.val.target, (splitCompl N hK hFr p₂).2.1⟩⟩ := by
  have heq_p : (splitCompl N hK hFr p₁).1.val.path.comp
        ((splitCompl N hK hFr p₁).2.1.cons e.down.arrow) =
      (splitCompl N hK hFr p₂).1.val.path.comp (splitCompl N hK hFr p₂).2.1 := by
    rw [Path.comp_cons, ← (splitCompl N hK hFr p₁).2.2, ← e.down.eq_cons,
      ← (splitCompl N hK hFr p₂).2.2]
  obtain ⟨hidx, hr⟩ := splitCompl_uniq hFr heq_p
  refine ⟨hidx, ?_⟩
  have haux : ∀ {q₁ q₂ : Fr} (hq : q₁ = q₂)
      (r₁ : Path q₁.val.target p₁.val.target) (r₂ : Path q₂.val.target p₂.val.target),
      (hq ▸ (⟨p₂.val.target, r₁.cons e.down.arrow⟩ : UnfoldingVertex q₁.val.target)) =
        (⟨p₂.val.target, r₂⟩ : UnfoldingVertex q₂.val.target) →
      @Quiver.Hom (UnfoldingVertex q₂.val.target) _
        (hq ▸ (⟨p₁.val.target, r₁⟩ : UnfoldingVertex q₁.val.target)) ⟨p₂.val.target, r₂⟩ := by
    intro q₁ q₂ hq r₁ r₂ hr'
    subst hq; dsimp at hr'
    have hp : (r₁.cons e.down.arrow : Path q₁.val.target p₂.val.target) = r₂ :=
      eq_of_heq ((UnfoldingVertex.mk.injEq _ _ _ _).mp hr').2
    exact ULift.up ⟨e.down.arrow, hp.symm⟩
  exact haux hidx (splitCompl N hK hFr p₁).2.1 (splitCompl N hK hFr p₂).2.1 hr

private def unfoldingComplLtBwdHom {H : Type u} [Quiver.{v} H] (S : H)
    (N : ℕ) (K : Finset (UnfoldingVertex S))
    (hK : ∀ p : UnfoldingVertex S, p ∈ K ↔ p.path.length < N)
    (Fr : Finset (UnfoldingVertex S))
    (hFr : ∀ p : UnfoldingVertex S, p ∈ Fr ↔ p.path.length = N)
    {p₁ p₂ : ComplSubquiver (K : Set (UnfoldingVertex S))}
    (g : (⟨(splitCompl N hK hFr p₁).1, ⟨p₁.val.target, (splitCompl N hK hFr p₁).2.1⟩⟩ :
      UnfoldingForest (fun p : Fr ↦ p.val.target)) ⟶
      ⟨(splitCompl N hK hFr p₂).1, ⟨p₂.val.target, (splitCompl N hK hFr p₂).2.1⟩⟩) : p₁ ⟶ p₂ :=
  let haux : ∀ {q₁ q₂ : Fr} (hq : q₁ = q₂)
      (r₁ : Path q₁.val.target p₁.val.target) (r₂ : Path q₂.val.target p₂.val.target),
      p₁.val.path = q₁.val.path.comp r₁ → p₂.val.path = q₂.val.path.comp r₂ →
      ((hq ▸ (⟨p₁.val.target, r₁⟩ : UnfoldingVertex q₁.val.target)) ⟶
        (⟨p₂.val.target, r₂⟩ : UnfoldingVertex q₂.val.target)) →
      (p₁ ⟶ p₂) := by
    intro q₁ q₂ hq r₁ r₂ h1 h2 f
    subst hq; dsimp at f
    let arr := f.down.arrow
    have hf : r₂ = r₁.cons arr := f.down.eq_cons
    exact ULift.up ⟨arr, by rw [h2, h1, hf, Path.comp_cons]⟩
  haux g.1 (splitCompl N hK hFr p₁).2.1 (splitCompl N hK hFr p₂).2.1
    (splitCompl N hK hFr p₁).2.2 (splitCompl N hK hFr p₂).2.2 g.2

private def unfoldingComplLtEquivForestClean {H : Type u} [Quiver.{v} H] (S : H)
    (N : ℕ) (K : Finset (UnfoldingVertex S))
    (hK : ∀ p : UnfoldingVertex S, p ∈ K ↔ p.path.length < N)
    (Fr : Finset (UnfoldingVertex S))
    (hFr : ∀ p : UnfoldingVertex S, p ∈ Fr ↔ p.path.length = N) :
    Quiver.Equiv (ComplSubquiver (K : Set (UnfoldingVertex S)))
      (UnfoldingForest (fun p : Fr ↦ p.val.target)) where
  objEquiv :=
    { toFun := fun p ↦ ⟨(splitCompl N hK hFr p).1, ⟨p.val.target, (splitCompl N hK hFr p).2.1⟩⟩
      invFun := fun f ↦
        ⟨⟨f.val.target, f.idx.val.path.comp f.val.path⟩, fun hp ↦ by
          have h1 := (hK _).mp (Finset.mem_coe.mp hp)
          have h2 := (hFr f.idx.val).mp f.idx.property
          change (f.idx.val.path.comp f.val.path).length < N at h1
          rw [Path.length_comp, h2] at h1; omega⟩
      left_inv := fun p ↦
        Subtype.ext (UnfoldingVertex.ext rfl (heq_of_eq (splitCompl N hK hFr p).2.2.symm))
      right_inv := fun ⟨q, ⟨t, r⟩⟩ ↦ by
        let p : ComplSubquiver (K : Set (UnfoldingVertex S)) :=
          ⟨⟨t, q.val.path.comp r⟩, fun hp ↦ by
            have h1 := (hK _).mp (Finset.mem_coe.mp hp)
            have h2 := (hFr q.val).mp q.property
            change (q.val.path.comp r).length < N at h1
            rw [Path.length_comp, h2] at h1; omega⟩
        obtain ⟨hq, hr⟩ := splitCompl_uniq hFr (splitCompl N hK hFr p).2.2
        have aux : ∀ {q₁ q₂ : Fr} {r₁ : Path q₁.val.target t} {r₂ : Path q₂.val.target t}
            (hq' : q₂ = q₁),
            (hq' ▸ (⟨t, r₂⟩ : UnfoldingVertex q₂.val.target)) =
              (⟨t, r₁⟩ : UnfoldingVertex q₁.val.target) →
            (⟨q₁, ⟨t, r₁⟩⟩ : UnfoldingForest (fun q : Fr ↦ q.val.target)) =
              (⟨q₂, ⟨t, r₂⟩⟩ : UnfoldingForest (fun q : Fr ↦ q.val.target)) := by
          intro q₁ q₂ r₁ r₂ hq' hr'
          subst hq'
          have hrr : r₂ = r₁ := eq_of_heq ((UnfoldingVertex.mk.injEq t r₂ t r₁).mp hr').2
          subst hrr; rfl
        exact aux hq hr }
  homEquiv := fun {p₁ p₂} ↦
    { toFun := unfoldingComplLtFwdHom S N K hK Fr hFr
      invFun := unfoldingComplLtBwdHom S N K hK Fr hFr
      left_inv := fun _ ↦ Subsingleton.elim (α := p₁.val ⟶ p₂.val) _ _
      right_inv := fun ⟨hidx, f⟩ ↦ by
        have haux : ∀ {a₁ a₂ : Fr} (h : a₁ = a₂)
            (r₁ : Path a₁.val.target p₁.val.target) (r₂ : Path a₂.val.target p₂.val.target)
            (g₁ g₂ : @Quiver.Hom (UnfoldingVertex a₂.val.target) _
              (h ▸ (⟨p₁.val.target, r₁⟩ : UnfoldingVertex a₁.val.target)) ⟨p₂.val.target, r₂⟩),
            g₁ = g₂ := by
          intro a₁ a₂ h r₁ r₂ g₁ g₂
          subst h
          exact Subsingleton.elim g₁ g₂
        exact PSigma.ext rfl (heq_of_eq (haux hidx _ _ _ f)) }

private def disjointUnionQuiver_path_proj {ι : Type w} {G : ι → Type u} [∀ i, Quiver.{v} (G i)]
    {a b : DisjointUnionQuiver G} : Path a b →
    Σ' h : a.idx = b.idx, Nonempty (Path (h ▸ a.val : G b.idx) b.val)
  | .nil => ⟨rfl, ⟨.nil⟩⟩
  | .cons (b := mid) q ⟨h2, e'⟩ =>
    let pr := disjointUnionQuiver_path_proj q
    have h12 : a.idx = b.idx := pr.1.trans h2
    have aux : ∀ {i₁ i₂ i₃ : ι} (h₁ : i₁ = i₂) (h₂ : i₂ = i₃)
        {u₁ : G i₁} {u₂ : G i₂} {u₃ : G i₃},
        Nonempty (Path (h₁ ▸ u₁) u₂) → ((h₂ ▸ u₂) ⟶ u₃) →
          Nonempty (Path ((h₁.trans h₂) ▸ u₁) u₃) := by
      rintro i₁ _ _ rfl rfl u₁ u₂ u₃ ⟨π⟩ e; exact ⟨π.cons e⟩
    ⟨h12, aux pr.1 h2 pr.2 e'⟩

private lemma iterCycle_len {V : Type u} [Quiver.{v} V] {c : V} (q : Path c c) :
    ∀ k : ℕ, 0 < q.length → k ≤ (Nat.iterate (fun r : Path c c ↦ r.comp q) k .nil).length
  | 0, _ => Nat.zero_le _
  | k + 1, hq => by
    rw [Function.iterate_succ_apply', Path.length_comp]
    have := iterCycle_len q k hq
    omega

private def unfoldingForestSigmaIso {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) :
    Quiver.Equiv
      (DisjointUnionQuiver (fun p : (i : Fin n) × Fin (m i) ↦
        UnfoldingVertex (ρ p.1 p.2)))
      (DisjointUnionQuiver (fun i : Fin n ↦ UnfoldingForest (ρ i))) where
  objEquiv :=
    { toFun := fun a ↦ ⟨a.idx.1, ⟨a.idx.2, a.val⟩⟩
      invFun := fun b ↦ ⟨⟨b.idx, b.val.idx⟩, b.val.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  homEquiv := fun {a b} ↦
    { toFun := fun ⟨h, e⟩ ↦ by
        rcases a with ⟨⟨i₁, j₁⟩, x⟩; rcases b with ⟨⟨i₂, j₂⟩, y⟩
        change (⟨i₁, j₁⟩ : (i : Fin n) × Fin (m i)) = ⟨i₂, j₂⟩ at h
        injection h with hi hj; subst hi; have hj' : j₁ = j₂ := eq_of_heq hj; subst hj'
        exact ⟨rfl, ⟨rfl, e⟩⟩
      invFun := fun ⟨h, e⟩ ↦ by
        rcases a with ⟨⟨i₁, j₁⟩, x⟩; rcases b with ⟨⟨i₂, j₂⟩, y⟩
        change i₁ = i₂ at h; subst h
        change Σ' hj : j₁ = j₂, (hj ▸ x : UnfoldingVertex (ρ i₁ j₂)) ⟶ y at e
        rcases e with ⟨hj, e'⟩; subst hj; exact ⟨rfl, e'⟩
      left_inv := fun ⟨h, e⟩ ↦ by
        rcases a with ⟨⟨i₁, j₁⟩, x⟩; rcases b with ⟨⟨i₂, j₂⟩, y⟩
        change (⟨i₁, j₁⟩ : (i : Fin n) × Fin (m i)) = ⟨i₂, j₂⟩ at h
        injection h with hi hj; subst hi; have hj' : j₁ = j₂ := eq_of_heq hj; subst hj'; rfl
      right_inv := fun ⟨h, e⟩ ↦ by
        rcases a with ⟨⟨i₁, j₁⟩, x⟩; rcases b with ⟨⟨i₂, j₂⟩, y⟩
        change i₁ = i₂ at h; subst h
        change (Σ' hj : j₁ = j₂, (hj ▸ x : UnfoldingVertex (ρ i₁ j₂)) ⟶ y) at e
        rcases e with ⟨hj, e'⟩; subst hj; rfl }

private lemma isNonRedundant_of_disjointUnion {ι : Type w} {G : ι → Type u}
    [∀ i, Quiver.{v} (G i)] (hNR : IsNonRedundant (DisjointUnionQuiver G)) :
    ∀ i : ι, IsNonRedundant (G i) := by
  intro i
  rw [isNonRedundant_iff_unfolding_injective] at hNR ⊢
  intro u w ⟨e⟩
  have heq : (⟨i, u⟩ : DisjointUnionQuiver G) = ⟨i, w⟩ :=
    hNR _ _ ⟨((DisjointUnionQuiver.unfoldingEquivIncl G i u).symm.trans e).trans
      (DisjointUnionQuiver.unfoldingEquivIncl G i w)⟩
  exact eq_of_heq (DisjointUnionQuiver.mk.injEq _ _ _ _ |>.mp heq).2

private lemma pairwise_nonEquiv_of_isNonRedundant_disjointUnion {ι : Type w} {G : ι → Type u}
    [∀ i, Quiver.{v} (G i)] (hNE : ∀ i, Nonempty (G i))
    (hNR : IsNonRedundant (DisjointUnionQuiver G)) :
    ∀ i j : ι, i ≠ j → IsEmpty (Quiver.Equiv (G i) (G j)) := by
  intro i j hij
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨u⟩ := hNE i
  have eu : RootedEquiv (UnfoldingVertex (e.objEquiv u)) (unfoldingRoot (e.objEquiv u))
      (UnfoldingVertex u) (unfoldingRoot u) :=
    (unfoldingEquivOfStarBij e.toPrefunctor e.star_bijective u).symm
  have hD : (⟨i, u⟩ : DisjointUnionQuiver G) = ⟨j, e.objEquiv u⟩ :=
    ((isNonRedundant_iff_unfolding_injective (DisjointUnionQuiver G)).mp hNR) _ _
      ⟨((DisjointUnionQuiver.unfoldingEquivIncl G i u).symm.trans eu.symm).trans
        (DisjointUnionQuiver.unfoldingEquivIncl G j (e.objEquiv u))⟩
  exact hij (congrArg DisjointUnionQuiver.idx hD)

/-- **Multi-spider decomposition theorem**: every finite sink-free rooted quiver `(H, S)` has
unfolding tree almost isomorphic to a rooted multi-component spider product
`MultiSpiderGraph G ρ` (`0 < n`, `∀ i, 0 < m i`) whose components `G i` are nonempty, finite,
source-free, sink-free, weakly connected, pairwise non-isomorphic, and satisfy
`IsNonRedundant (DisjointUnionQuiver G)`. -/
theorem exists_multiSpider_almostIsomorphic_of_hasNoSinks
    {H : Type u} [Quiver.{v} H] [Finite H] [∀ a b : H, Finite (a ⟶ b)] (S : H)
    (hRoot : RootedConnected S) (hNS : HasNoSinks H) :
    ∃ (n : ℕ) (G : Fin n → Type u) (_ : ∀ i, Quiver.{v} (G i))
      (_ : ∀ i, Finite (G i)) (_ : ∀ i (a b : G i), Finite (a ⟶ b))
      (m : Fin n → ℕ) (ρ : ∀ i : Fin n, Fin (m i) → G i),
      0 < n ∧ (∀ i, Nonempty (G i)) ∧ (∀ i, IsSourceFree (G i)) ∧ (∀ i, HasNoSinks (G i)) ∧
      (∀ i, Subsingleton (WeaklyConnectedComponent (G i))) ∧
      (∀ i, IsNonRedundant (G i)) ∧
      (∀ i j : Fin n, i ≠ j → IsEmpty (Quiver.Equiv (G i) (G j))) ∧
      IsNonRedundant (DisjointUnionQuiver G) ∧
      (∀ i, 0 < m i) ∧
      RootedConnected (MultiSpiderGraph.root : MultiSpiderGraph G ρ) ∧
      AlmostIsomorphicUnfoldingTrees S (MultiSpiderGraph.root : MultiSpiderGraph G ρ) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : ∀ a b : H, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  let N := Fintype.card H
  let B : Set (UnfoldingVertex S) := { p : UnfoldingVertex S | p.path.length < N }
  have hB_fin : B.Finite := finite_unfoldingVertex_length_lt S N
  let K : Finset (UnfoldingVertex S) := hB_fin.toFinset
  have hK_mem (p : UnfoldingVertex S) : p ∈ K ↔ p.path.length < N := hB_fin.mem_toFinset
  have hK_pc : IsPrefixClosed K := by
    intro a b ⟨e⟩ hb
    rw [hK_mem] at hb ⊢
    have hlen : b.path.length = a.path.length + 1 := by rw [e.down.eq_cons, Path.length_cons]
    omega
  let Fr : Finset (UnfoldingVertex S) :=
    (finite_unfoldingVertex_length_lt S (N + 1)).toFinset.filter fun p ↦ p.path.length = N
  have hFr_mem (p : UnfoldingVertex S) : p ∈ Fr ↔ p.path.length = N := by
    simp only [Fr, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨And.right, fun h ↦ ⟨by omega, h⟩⟩
  have hFr_rec : ∀ p ∈ Fr, ∃ c : H, (∃ q : Path c c, 0 < q.length) ∧ Nonempty (Path c p.target) :=
    fun p hp ↦ recVert_of_path_ge_card p.path (by rw [(hFr_mem p).mp hp])
  let frToRec (p : Fr) : RecVert H := ⟨p.val.target, hFr_rec p.val p.property⟩
  let eCompl : Quiver.Equiv (ComplSubquiver (K : Set (UnfoldingVertex S)))
      (UnfoldingForest (fun p : Fr ↦ (frToRec p).val)) :=
    unfoldingComplLtEquivForestClean S N K hK_mem Fr hFr_mem
  let rel := coarsestNecRel (RecVert H)
  let _ : Nonempty (RecVert H) := nonempty_recVert_of_hasNoSinks hNS S
  let _ : Nonempty (SmallNecQuot rel) :=
    ⟨SmallNecQuot.mk (NecQuotient.mk rel (Classical.arbitrary _))⟩
  let _ : Nonempty (WeaklyConnectedComponent (SmallNecQuot rel)) :=
    ⟨WeaklyConnectedComponent.mk (Classical.arbitrary _)⟩
  have _ : Finite (WeaklyConnectedComponent (SmallNecQuot rel)) := Quotient.finite _
  let _ : Fintype (WeaklyConnectedComponent (SmallNecQuot rel)) := Fintype.ofFinite _
  let n := Fintype.card (WeaklyConnectedComponent (SmallNecQuot rel))
  have hn : 0 < n := Fintype.card_pos
  let eIdx : Fin n ≃ WeaklyConnectedComponent (SmallNecQuot rel) :=
    (Fintype.equivFin (WeaklyConnectedComponent (SmallNecQuot rel))).symm
  let G : Fin n → Type u := fun i ↦ CompSub (eIdx i)
  have hNE : ∀ i, Nonempty (G i) := fun i ↦
    let ⟨x, hx⟩ := Quotient.exists_rep (eIdx i)
    ⟨⟨x, hx⟩⟩
  have hNS_small : HasNoSinks (SmallNecQuot rel) :=
    HasNoSinks.ofEquiv (smallNecQuotEquiv rel).symm
      (NecQuotient.hasNoSinks rel (hasNoSinks_recVert hNS))
  have hSrc_small : IsSourceFree (SmallNecQuot rel) :=
    IsSourceFree.ofEquiv (smallNecQuotEquiv rel).symm
      (NecQuotient.isSourceFree rel isSourceFree_recVert)
  have hNR_small : IsNonRedundant (SmallNecQuot rel) :=
    IsNonRedundant.ofEquiv (smallNecQuotEquiv rel)
      (isNonRedundant_necQuotient_coarsestNecRel (RecVert H))
  let hEquivD : Quiver.Equiv (SmallNecQuot rel) (DisjointUnionQuiver G) :=
    (smallNecQuotDecompEquiv rel).comp
      (DisjointUnionQuiver.reindexEquiv eIdx.symm fun C ↦ by
        have hce : eIdx (eIdx.symm C) = C := eIdx.apply_symm_apply C
        exact
          { objEquiv :=
              { toFun := fun x ↦ ⟨x.val, x.mem.trans hce.symm⟩
                invFun := fun y ↦ ⟨y.val, y.mem.trans hce⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            homEquiv := _root_.Equiv.refl _ })
  have hNR_D : IsNonRedundant (DisjointUnionQuiver G) :=
    IsNonRedundant.ofEquiv hEquivD.symm hNR_small
  let toG (a : RecVert H) : DisjointUnionQuiver G :=
    hEquivD.objEquiv (SmallNecQuot.mk (NecQuotient.mk rel a))
  have hReachComp : ∀ (i : Fin n) (x : G i),
      ∃ (p : Fr) (hidx : (toG (frToRec p)).idx = i),
        Nonempty (Path (hidx ▸ (toG (frToRec p)).val : G i) x) := by
    intro i x
    let q₀ : SmallNecQuot rel := hEquivD.objEquiv.symm ⟨i, x⟩
    obtain ⟨r₀, hr₀⟩ := NecQuotient.mk_surjective rel q₀.val
    have hq₀ : SmallNecQuot.mk (NecQuotient.mk rel r₀) = q₀ := by
      exact congrArg SmallNecQuot.mk hr₀
    obtain ⟨c', ⟨q', hq'⟩, ⟨π_cr⟩⟩ := r₀.has_cycle
    obtain ⟨πSc'⟩ := hRoot.nonempty_path c'
    let fullPath : Path S r₀.val :=
      (πSc'.comp (Nat.iterate (fun r : Path c' c' ↦ r.comp q') N .nil)).comp π_cr
    have hfull_len : N ≤ fullPath.length := by
      dsimp [fullPath]; simp only [Path.length_comp]
      have := iterCycle_len q' N hq'; omega
    let sp := splitPathAt N fullPath hfull_len
    let pFr : Fr := ⟨⟨sp.1, sp.2.1⟩, (hFr_mem ⟨sp.1, sp.2.1⟩).mpr sp.2.2.2.2⟩
    have hpi_rec : Nonempty (Path (frToRec pFr) r₀) :=
      recVert_reach_of_path sp.2.2.1 (frToRec pFr).has_cycle r₀.has_cycle
    let π_G : Path (toG (frToRec pFr)) (hEquivD.objEquiv q₀) :=
      Path.cast rfl (congrArg hEquivD.objEquiv hq₀)
        (hEquivD.toPrefunctor.mapPath ((smallNecQuotEquiv rel).symm.toPrefunctor.mapPath
          ((NecQuotient.proj rel).mapPath hpi_rec.some)))
    have hto : hEquivD.objEquiv q₀ = ⟨i, x⟩ := hEquivD.objEquiv.apply_symm_apply ⟨i, x⟩
    let pr := disjointUnionQuiver_path_proj (Path.cast rfl hto π_G)
    exact ⟨pFr, pr.1, pr.2⟩
  let fib (i : Fin n) := { p : Fr // (toG (frToRec p)).idx = i }
  let m : Fin n → ℕ := fun i ↦ Fintype.card (fib i)
  have hm : ∀ i : Fin n, 0 < m i := fun i ↦ by
    obtain ⟨x⟩ := hNE i
    obtain ⟨p, hidx, _⟩ := hReachComp i x
    exact Fintype.card_pos_iff.mpr ⟨⟨p, hidx⟩⟩
  let ρ : ∀ i : Fin n, Fin (m i) → G i := fun i j ↦
    let p := (Fintype.equivFin (fib i)).symm j
    p.property ▸ (toG (frToRec p.val)).val
  have hRootMulti : RootedConnected (MultiSpiderGraph.root : MultiSpiderGraph G ρ) := by
    refine rooted_multiSpider_of_hasNoSinks ρ fun i x ↦ ?_
    obtain ⟨p, hidx, hpath⟩ := hReachComp i x
    let j : Fin (m i) := Fintype.equivFin (fib i) ⟨p, hidx⟩
    have hj : ρ i j = (hidx ▸ (toG (frToRec p)).val : G i) := by
      dsimp [ρ, j]
      rw [_root_.Equiv.symm_apply_apply]
    exact ⟨j, hj ▸ hpath⟩
  have hW : ∀ i : Fin n, Subsingleton (WeaklyConnectedComponent (G i)) := fun i ↦
    subsingleton_wcc_compSub (eIdx i)
  have hNS_G : ∀ i : Fin n, HasNoSinks (G i) := fun i ↦
    compSubHasNoSinks hNS_small (eIdx i)
  have hSrc_G : ∀ i : Fin n, IsSourceFree (G i) := fun i ↦
    compSubIsSourceFree hSrc_small (eIdx i)
  have hNR_G : ∀ i : Fin n, IsNonRedundant (G i) := isNonRedundant_of_disjointUnion hNR_D
  have hPair : ∀ i j : Fin n, i ≠ j → IsEmpty (Quiver.Equiv (G i) (G j)) :=
    pairwise_nonEquiv_of_isNonRedundant_disjointUnion hNE hNR_D
  let eFrSig : Fr ≃ Σ i : Fin n, Fin (m i) :=
    (_root_.Equiv.sigmaFiberEquiv (fun p : Fr ↦ (toG (frToRec p)).idx)).symm.trans
      (_root_.Equiv.sigmaCongrRight fun i ↦ Fintype.equivFin (fib i))
  have eFrSig_target : ∀ p : Fr,
      (MultiSpiderGraph.comp (eFrSig p).1 (ρ (eFrSig p).1 (eFrSig p).2) :
        MultiSpiderGraph G ρ) = .comp (toG (frToRec p)).idx (toG (frToRec p)).val := fun p ↦ by
    change MultiSpiderGraph.comp (toG (frToRec p)).idx
        (((Fintype.equivFin (fib (toG (frToRec p)).idx)).symm
            (Fintype.equivFin (fib (toG (frToRec p)).idx) ⟨p, rfl⟩)).property ▸
          (toG (frToRec ((Fintype.equivFin (fib (toG (frToRec p)).idx)).symm
            (Fintype.equivFin (fib (toG (frToRec p)).idx) ⟨p, rfl⟩)).val)).val) =
      MultiSpiderGraph.comp (toG (frToRec p)).idx (toG (frToRec p)).val
    have hsym : (Fintype.equivFin (fib (toG (frToRec p)).idx)).symm
        (Fintype.equivFin (fib (toG (frToRec p)).idx) ⟨p, rfl⟩) =
        (⟨p, rfl⟩ : fib (toG (frToRec p)).idx) :=
      (Fintype.equivFin _).symm_apply_apply (⟨p, rfl⟩ : fib (toG (frToRec p)).idx)
    exact congrArg (fun (q : fib (toG (frToRec p)).idx) ↦
      (MultiSpiderGraph.comp (toG (frToRec p)).idx (q.property ▸ (toG (frToRec q.val)).val) :
        MultiSpiderGraph G ρ)) hsym
  have hTreeEquiv (p : Fr) :
      Nonempty (RootedEquiv (UnfoldingVertex (frToRec p).val) (unfoldingRoot (frToRec p).val)
        (UnfoldingVertex (ρ (eFrSig p).1 (eFrSig p).2))
        (unfoldingRoot (ρ (eFrSig p).1 (eFrSig p).2))) := by
    have e1 := (unfoldingEquivRecVert (frToRec p)).symm
    have e2 := unfoldingEquivOfNecQuotient rel (frToRec p)
    have e3 := unfoldingEquivOfStarBij (smallNecQuotEquiv rel).symm.toPrefunctor
      (smallNecQuotEquiv rel).symm.star_bijective (NecQuotient.mk rel (frToRec p))
    have e4 := unfoldingEquivOfStarBij hEquivD.toPrefunctor hEquivD.star_bijective
      (SmallNecQuot.mk (NecQuotient.mk rel (frToRec p)))
    have e5 := (DisjointUnionQuiver.unfoldingEquivIncl G (toG (frToRec p)).idx
      (toG (frToRec p)).val).symm
    have e6 := MultiSpiderGraph.unfoldingEquivComp G ρ (eFrSig p).1 (ρ (eFrSig p).1 (eFrSig p).2)
    have e7 := unfoldingRootCast (eFrSig_target p)
    have e8 := (MultiSpiderGraph.unfoldingEquivComp G ρ (toG (frToRec p)).idx
      (toG (frToRec p)).val).symm
    exact ⟨(((((e1.trans e2).trans e3).trans e4).trans e5).trans
      ((e6.trans e7).trans e8).symm)⟩
  let eForest : Quiver.Equiv (UnfoldingForest (fun p : Fr ↦ (frToRec p).val))
      (DisjointUnionQuiver (fun i : Fin n ↦ UnfoldingForest (ρ i))) :=
    (DisjointUnionQuiver.reindexEquiv eFrSig fun p ↦ (hTreeEquiv p).some.toEquiv).comp
      (unfoldingForestSigmaIso ρ)
  have hAlmost : AlmostIsomorphicUnfoldingTrees S
      (MultiSpiderGraph.root : MultiSpiderGraph G ρ) := by
    refine AlmostIsomorphic.trans ⟨K, ∅, hK_pc, isPrefixClosed_empty,
      ⟨(eCompl.comp eForest).comp (complEmptyEquiv' _).symm⟩⟩ ?_
    exact (almostIsomorphic_unfoldingComplRoot'
      (MultiSpiderGraph.root : MultiSpiderGraph G ρ)
      (unfoldingComplRootMultiSpiderGraphEquiv ρ)).symm
  exact ⟨n, G, inferInstance, fun _ ↦ inferInstance, fun _ _ _ ↦ inferInstance,
    m, ρ, hn, hNE, hSrc_G, hNS_G, hW, hNR_G, hPair, hNR_D, hm, hRootMulti, hAlmost⟩

end SpiderDecompositionTheorem

end Quiver
