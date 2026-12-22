module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic

import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Relabel
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Link

/-!
# Combinatorial Boundaries, Stellar Euler Invariance, and Closed Manifold Boundaries

Stellar-subdivision and relabeling invariance of the combinatorial Euler characteristic,
reflection of combinatorial balls under injective relabelings, face-link permanence for
combinatorial balls and combinatorial manifolds, weak pseudomanifold structure of combinatorial
manifolds, commutation of pseudomanifold boundaries with links and stellar subdivisions, the
combinatorial $(m - 1)$-sphere boundary theorem for combinatorial $m$-balls ($m \ge 1$), and the
closed $(d - 1)$-manifold structure of $\partial_d K$ ($\partial_{d - 1}(\partial_d K) = \bot$).
All results are proved unconditionally under standard Lean axioms.

## Main results

Inside `PaperLib.PreAbstractSimplicialComplex`:

- `eulerChar_stellarSubdivision`, `StellarEquivalent.eulerChar_eq`,
  `StellarEquivalentUpToRelabeling.eulerChar_eq`, `IsCombinatorialBall.eulerChar_eq_one`,
  `IsCombinatorialSphere.eulerChar_eq`:
  invariance of `eulerChar` under stellar subdivisions and intrinsic stellar equivalence, with
  Euler characteristics of combinatorial balls and spheres.
- `IsCombinatorialBall.of_map`, `isCombinatorialBall_map_iff`,
  `IsCombinatorialBall.link_isCombinatorialSphere_or_isCombinatorialBall`,
  `IsCombinatorialBall.isCombinatorialManifold`,
  `IsCombinatorialManifold.link_isCombinatorialSphere_or_isCombinatorialBall`:
  relabeling reflection for combinatorial balls and face-link permanence for combinatorial balls
  and combinatorial manifolds.
- `IsCombinatorialManifold.isWeakPseudomanifold`,
  `IsCombinatorialBall.isWeakPseudomanifold`, `link_pseudomanifoldBoundary_eq`,
  `map_pseudomanifoldBoundary`, `pseudomanifoldBoundary_stellarSubdivision`,
  `pseudomanifoldBoundary_stellarSubdivision_of_notMem`,
  `IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary`,
  `IsCombinatorialManifold.mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link`,
  `IsCombinatorialManifold.notMem_pseudomanifoldBoundary_iff_isCombinatorialSphere_link`,
  `IsCombinatorialManifold.isCombinatorialManifold_pseudomanifoldBoundary`,
  `IsCombinatorialManifold.pseudomanifoldBoundary_pseudomanifoldBoundary`,
  `IsCombinatorialManifold.isClosedWeakPseudomanifold_pseudomanifoldBoundary`:
  weak pseudomanifold structure, boundary--link commutation, spherical boundaries of balls,
  boundary vs. interior face-link classification, and closed combinatorial manifold structure of
  $\partial_d K$.

Inside `PaperLib.AbstractSimplicialComplex`:

- `isWeakPseudomanifold_of_isCombinatorialManifold`,
  `isCombinatorialManifold_pseudomanifoldBoundary`,
  `pseudomanifoldBoundary_pseudomanifoldBoundary`,
  `isClosedWeakPseudomanifold_pseudomanifoldBoundary`:
  abstract simplicial complex lifts.

## References

* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*,
  Springer-Verlag, Berlin--Heidelberg--New York (1972), `doi:10.1007/978-3-642-81735-9`.
* D. E. Galewski and R. J. Stern, *Classification of Simplicial Triangulations of Topological
  Manifolds*, Annals of Mathematics 111 (1980), no. 1, 1--34, `doi:10.2307/1971215`.
* Alexey V. Gavrilov, *The Euler characteristic of a triangulated manifold in terms of
  even-dimensional faces*, arXiv:2510.23623 (2025) (source licensed under CC BY 4.0).

## Tags

simplicial complex, combinatorial manifold, combinatorial ball, combinatorial sphere,
pseudomanifold boundary, stellar subdivision, Euler characteristic
-/

public section

open Finset
open PreAbstractSimplicialComplex

namespace PaperLib.PreAbstractSimplicialComplex

/-! ### 1. Stellar equivalence invariance of the combinatorial Euler characteristic -/

section StellarEuler

private lemma mem_faces_iff {ι : Type*} {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K.faces ↔ σ ∈ K := Iff.rfl

private lemma eulerChar_eq_zero_of_infinite {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (hK : ¬ K.faces.Finite) : K.eulerChar = 0 := by
  rw [eulerChar_def, finsum_of_infinite_support]
  intro hfin
  have hsupp : Function.support (fun σ : TauCeti.SetLike.Face K ↦ (-1 : ℤ) ^ (σ.val.card + 1)) =
      Set.univ := Set.eq_univ_of_forall fun _ ↦ pow_ne_zero _ (by decide)
  rw [hsupp] at hfin
  have himg : K.faces = Subtype.val '' (Set.univ : Set (TauCeti.SetLike.Face K)) := by
    ext σ; exact ⟨fun hσ ↦ ⟨⟨σ, hσ⟩, trivial, rfl⟩, fun ⟨τ, _, hτ⟩ ↦ hτ ▸ τ.property⟩
  exact hK (himg ▸ hfin.image Subtype.val)

private lemma eulerChar_sup_add_eulerChar_inf {ι : Type*}
    {K L : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (hL : L.faces.Finite) :
    (K ⊔ L).eulerChar + (K ⊓ L).eulerChar = K.eulerChar + L.eulerChar := by
  classical
  have hsup : (K ⊔ L).faces.Finite := (hK.union hL).subset fun _ h ↦ mem_sup.mp h
  have hinf : (K ⊓ L).faces.Finite := hK.subset fun _ h ↦ (mem_inf.mp h).1
  have hunion : hK.toFinset ∪ hL.toFinset = hsup.toFinset := by
    ext τ; simp only [Finset.mem_union, Set.Finite.mem_toFinset, mem_faces_iff, mem_sup]
  have hinter : hK.toFinset ∩ hL.toFinset = hinf.toFinset := by
    ext τ; simp only [Finset.mem_inter, Set.Finite.mem_toFinset, mem_faces_iff, mem_inf]
  rw [eulerChar_eq_sum_toFinset hsup, eulerChar_eq_sum_toFinset hinf,
    eulerChar_eq_sum_toFinset hK, eulerChar_eq_sum_toFinset hL, ← hunion, ← hinter,
    Finset.sum_union_inter]

private lemma eulerChar_map_of_injective' {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ} (hf : Function.Injective f) :
    (K.map f).eulerChar = K.eulerChar := by
  let e : TauCeti.SetLike.Face K ≃ TauCeti.SetLike.Face (K.map f) :=
    Equiv.ofBijective (fun σ ↦ ⟨σ.val.image f, mem_map_iff.mpr ⟨σ.val, σ.property, rfl⟩⟩)
      ⟨fun σ₁ σ₂ h ↦ Subtype.ext ((Finset.image_injective hf) (congrArg Subtype.val h)),
       fun τ ↦ let ⟨σ, hσ, hEq⟩ := mem_map_iff.mp τ.property; ⟨⟨σ, hσ⟩, Subtype.ext hEq⟩⟩
  rw [eulerChar_def, eulerChar_def, ← finsum_comp_equiv e]
  refine finsum_congr fun σ ↦ ?_
  change (-1 : ℤ) ^ ((σ.val.image f).card + 1) = (-1 : ℤ) ^ (σ.val.card + 1)
  rw [Finset.card_image_of_injective σ.val hf]

/-- Stellar subdivision of a finite-face precomplex `K` at a face `σ ∈ K` with a fresh vertex `v`
preserves the combinatorial Euler characteristic. -/
theorem eulerChar_stellarSubdivision {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {v : ι}
    (hK : K.faces.Finite) (hσ : σ ∈ K) (hv : ({v} : Finset ι) ∉ K) :
    (stellarSubdivision K σ v).eulerChar = K.eulerChar := by
  have hK' : (stellarSubdivision K σ v).faces.Finite := finite_faces_stellarSubdivision hK
  have hv' : ({v} : Finset ι) ∈ stellarSubdivision K σ v :=
    singleton_mem_stellarSubdivision_iff.mpr hσ
  have h1 := eulerChar_eq_deletion_add_one_sub_link v hK' hv'
  rw [deletion_stellarSubdivision_singleton hv, link_stellarSubdivision_singleton hv] at h1
  have hA : (closedStar K σ).faces.Finite := hK.subset closedStar_le
  have hB : (deletion K σ).faces.Finite := hK.subset deletion_le
  have h2 := eulerChar_sup_add_eulerChar_inf hA hB
  rw [closedStar_sup_deletion] at h2
  obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hσ).1
  have hcone : (closedStar K σ).eulerChar = 1 := (isCone_closedStar hσ ha).eulerChar_eq_one hA
  linarith

/-- Stellar equivalent simplicial precomplexes have equal combinatorial Euler characteristics. -/
theorem StellarEquivalent.eulerChar_eq {ι : Type*} [DecidableEq ι]
    {K L : PreAbstractSimplicialComplex ι} (h : StellarEquivalent K L) :
    K.eulerChar = L.eulerChar := by
  by_cases hK : K.faces.Finite
  · refine (h.induction_on
      (P := fun A B ↦
        (A.faces.Finite ↔ B.faces.Finite) ∧ (A.faces.Finite → A.eulerChar = B.eulerChar))
      (fun A B hM ↦ ⟨hM.finite_faces_iff, fun hAf ↦ ?_⟩)
      (fun _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩)
      (fun _ _ ih ↦ ⟨ih.1.symm, fun hBf ↦ (ih.2 (ih.1.mpr hBf)).symm⟩)
      (fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, fun hAf ↦ (h1.2 hAf).trans (h2.2 (h1.1.mp hAf))⟩)).2 hK
    obtain ⟨σ, v, hσ, hv, rfl⟩ := isStellarMove_iff.mp hM
    exact (eulerChar_stellarSubdivision hAf hσ hv).symm
  · rw [eulerChar_eq_zero_of_infinite hK,
      eulerChar_eq_zero_of_infinite (fun hLf ↦ hK (h.finite_faces_iff.mpr hLf))]

/-- Intrinsically stellar equivalent simplicial precomplexes have equal combinatorial Euler
characteristics. -/
theorem StellarEquivalentUpToRelabeling.eulerChar_eq {ι : Type*} [DecidableEq ι]
    {K L : PreAbstractSimplicialComplex ι} (h : StellarEquivalentUpToRelabeling K L) :
    K.eulerChar = L.eulerChar :=
  h.induction_on (P := fun A B ↦ A.eulerChar = B.eulerChar)
    (fun _ _ f g he ↦ by
      rw [← eulerChar_map_of_injective' f.injective, ← eulerChar_map_of_injective' g.injective]
      exact StellarEquivalent.eulerChar_eq he)
    (fun _ ↦ rfl)
    (fun _ _ ih ↦ ih.symm)
    (fun _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- Every combinatorial $d$-ball has combinatorial Euler characteristic $1$. -/
theorem IsCombinatorialBall.eulerChar_eq_one {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (h : IsCombinatorialBall K d) :
    K.eulerChar = 1 := by
  obtain ⟨V, hV, he⟩ := isCombinatorialBall_iff.mp h
  exact (StellarEquivalentUpToRelabeling.eulerChar_eq he).trans
    (eulerChar_simplex (Finset.card_pos.mp (by omega)))

/-- Every combinatorial $d$-sphere has combinatorial Euler characteristic $1 + (-1)^d$. -/
theorem IsCombinatorialSphere.eulerChar_eq {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (h : IsCombinatorialSphere K d) :
    K.eulerChar = 1 + (-1 : ℤ) ^ d := by
  obtain ⟨V, hV, he⟩ := isCombinatorialSphere_iff.mp h
  rw [StellarEquivalentUpToRelabeling.eulerChar_eq he,
    eulerChar_simplexBoundary (d := d + 1) hV, pow_succ, pow_succ]
  ring

end StellarEuler

/-! ### 2. Relabeling reflection and face-link permanence for balls and manifolds -/

section BallMapReflection

/-- An injective vertex relabeling reflects `IsCombinatorialBall`. -/
theorem IsCombinatorialBall.of_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {n : ℕ} {f : ι → κ} (hf : Function.Injective f)
    (h : IsCombinatorialBall (K.map f) n) : IsCombinatorialBall K n :=
  _root_.PreAbstractSimplicialComplex.IsCombinatorialBall.of_map hf h

/-- An injective vertex relabeling preserves and reflects `IsCombinatorialBall`. -/
@[simp]
theorem isCombinatorialBall_map_iff {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {n : ℕ} {f : ι → κ} (hf : Function.Injective f) :
    IsCombinatorialBall (K.map f) n ↔ IsCombinatorialBall K n :=
  _root_.PreAbstractSimplicialComplex.isCombinatorialBall_map_iff hf

end BallMapReflection

section BallAndManifoldLinks

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {τ : Finset ι} {n d : ℕ}

/-- **Face-link permanence for combinatorial balls**: in a combinatorial $n$-ball $K$, the link of
every face $\tau \in K$ with $\lvert\tau\rvert \le n$ is either a combinatorial
$(n - \lvert\tau\rvert)$-sphere or a combinatorial $(n - \lvert\tau\rvert)$-ball. -/
theorem IsCombinatorialBall.link_isCombinatorialSphere_or_isCombinatorialBall
    (hK : IsCombinatorialBall K n) (hτ : τ ∈ K) (hcard : τ.card ≤ n) :
    IsCombinatorialSphere (link K τ) (n - τ.card) ∨
      IsCombinatorialBall (link K τ) (n - τ.card) :=
  hK.isCombinatorialManifold.isCombinatorialSphere_or_isCombinatorialBall_link hτ hcard

/-- Every combinatorial $n$-ball is a combinatorial $n$-manifold. -/
theorem IsCombinatorialBall.isCombinatorialManifold (hK : IsCombinatorialBall K n) :
    IsCombinatorialManifold K n :=
  _root_.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold hK

/-- **Face-link permanence for combinatorial manifolds**: in a combinatorial $d$-manifold $K$, the
link of every face $\tau \in K$ with $\lvert\tau\rvert \le d$ is either a combinatorial
$(d - \lvert\tau\rvert)$-sphere or a combinatorial $(d - \lvert\tau\rvert)$-ball. -/
theorem IsCombinatorialManifold.link_isCombinatorialSphere_or_isCombinatorialBall
    (hK : IsCombinatorialManifold K d) (hτ : τ ∈ K) (hcard : τ.card ≤ d) :
    IsCombinatorialSphere (link K τ) (d - τ.card) ∨
      IsCombinatorialBall (link K τ) (d - τ.card) :=
  hK.isCombinatorialSphere_or_isCombinatorialBall_link hτ hcard

end BallAndManifoldLinks

/-! ### 3. Weak pseudomanifold structure, boundary--link commutation, and closed boundaries -/

section PseudomanifoldAndBoundary

private lemma incidentFacets_encard_eq_one_of_isCombinatorialBall_zero
    {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι}
    (hρ : K.IsRidge d ρ) (hb : IsCombinatorialBall (link K ρ) 0) :
    (K.incidentFacets d ρ).encard = 1 := by
  obtain ⟨hρK, hρc⟩ := isRidge_iff.mp hρ
  obtain ⟨u, hlink⟩ := isCombinatorialBall_zero_iff.mp hb
  have hu_mem : ({u} : Finset ι) ∈ link K ρ :=
    hlink.symm ▸ self_mem_simplex.mpr (singleton_nonempty u)
  obtain ⟨-, hdis, huK⟩ := mem_link_nonempty.mp hu_mem
  have huρ : u ∉ ρ := disjoint_singleton_left.mp hdis
  rw [singleton_union] at huK
  suffices hset : K.incidentFacets d ρ = {insert u ρ} by rw [hset, Set.encard_singleton]
  ext η; simp only [mem_incidentFacets_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hηK, hρη, hηc⟩ ↦ ?_,
    fun e ↦ e ▸ ⟨huK, subset_insert u ρ, by rw [card_insert_of_notMem huρ, hρc]⟩⟩
  obtain ⟨x, hx⟩ := card_eq_one.mp
    (by rw [card_sdiff_of_subset hρη, hηc, hρc]; omega : (η \ ρ).card = 1)
  have hη_eq : η = insert x ρ := by rw [← sdiff_union_of_subset hρη, hx, singleton_union]
  have hxl : ({x} : Finset ι) ∈ simplex ({u} : Finset ι) :=
    hlink ▸ mem_link_nonempty.mpr ⟨singleton_nonempty x,
      disjoint_singleton_left.mpr (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).2,
      by rwa [singleton_union, ← hη_eq]⟩
  exact mem_singleton.mp (singleton_mem_simplex.mp hxl) ▸ hη_eq

private lemma incidentFacets_encard_eq_two_of_isCombinatorialSphere_zero
    {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι}
    (hρ : K.IsRidge d ρ) (hs : IsCombinatorialSphere (link K ρ) 0) :
    (K.incidentFacets d ρ).encard = 2 := by
  obtain ⟨hρK, hρc⟩ := isRidge_iff.mp hρ
  obtain ⟨u, w, huw, hlink⟩ := isCombinatorialSphere_zero_iff.mp hs
  have hmem : ∀ x ∈ ({u, w} : Finset ι), x ∉ ρ ∧ insert x ρ ∈ K := fun x hx ↦ by
    obtain ⟨-, hdis, hface⟩ := mem_link_nonempty.mp (hlink.symm ▸
      singleton_mem_simplexBoundary.mpr
        ⟨hx, fun e ↦ huw (by have h1 := congrArg card e; simp [card_pair huw] at h1)⟩)
    exact ⟨disjoint_singleton_left.mp hdis, by rwa [singleton_union] at hface⟩
  obtain ⟨huρ, huK⟩ := hmem u (mem_insert_self u {w})
  obtain ⟨hwρ, hwK⟩ := hmem w (mem_insert_of_mem (mem_singleton_self w))
  have hne : insert u ρ ≠ insert w ρ := fun h ↦
    huw ((mem_insert.mp (h ▸ mem_insert_self u ρ)).resolve_right huρ)
  suffices hset : K.incidentFacets d ρ = {insert u ρ, insert w ρ} by
    rw [hset, Set.encard_pair hne]
  ext η; simp only [mem_incidentFacets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hηK, hρη, hηc⟩ ↦ ?_, fun h ↦ h.elim
    (fun e ↦ e ▸ ⟨huK, subset_insert u ρ, by rw [card_insert_of_notMem huρ, hρc]⟩)
    (fun e ↦ e ▸ ⟨hwK, subset_insert w ρ, by rw [card_insert_of_notMem hwρ, hρc]⟩)⟩
  obtain ⟨x, hx⟩ := card_eq_one.mp
    (by rw [card_sdiff_of_subset hρη, hηc, hρc]; omega : (η \ ρ).card = 1)
  have hη_eq : η = insert x ρ := by rw [← sdiff_union_of_subset hρη, hx, singleton_union]
  have hxl : ({x} : Finset ι) ∈ simplexBoundary ({u, w} : Finset ι) :=
    hlink ▸ mem_link_nonempty.mpr ⟨singleton_nonempty x,
      disjoint_singleton_left.mpr (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).2,
      by rwa [singleton_union, ← hη_eq]⟩
  rcases mem_insert.mp (singleton_mem_simplexBoundary.mp hxl).1 with rfl | hxw
  · exact Or.inl hη_eq
  · exact Or.inr (mem_singleton.mp hxw ▸ hη_eq)

/-- Every combinatorial $d$-manifold is a weak $d$-pseudomanifold. -/
theorem IsCombinatorialManifold.isWeakPseudomanifold {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : IsCombinatorialManifold K d) : K.IsWeakPseudomanifold d := by
  refine isWeakPseudomanifold_iff.mpr ⟨hK.isPure, fun ρ hρ ↦ ?_⟩
  obtain ⟨hρK, hρc⟩ := isRidge_iff.mp hρ
  rcases IsCombinatorialManifold.link_isCombinatorialSphere_or_isCombinatorialBall
      hK hρK hρc.le with hs | hb
  · rw [hρc, Nat.sub_self] at hs
    rw [incidentFacets_encard_eq_two_of_isCombinatorialSphere_zero hρ hs]
  · rw [hρc, Nat.sub_self] at hb
    rw [incidentFacets_encard_eq_one_of_isCombinatorialBall_zero hρ hb]
    decide

/-- Every combinatorial $d$-ball is a weak $d$-pseudomanifold. -/
theorem IsCombinatorialBall.isWeakPseudomanifold {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : IsCombinatorialBall K d) : K.IsWeakPseudomanifold d :=
  IsCombinatorialManifold.isWeakPseudomanifold (IsCombinatorialBall.isCombinatorialManifold hK)

private lemma isBoundaryRidge_link_iff {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {τ η : Finset ι}
    (hcard : τ.card < d) (hdis : Disjoint η τ) :
    (link K τ).IsBoundaryRidge (d - τ.card) η ↔ K.IsBoundaryRidge d (η ∪ τ) := by
  have hrid : (link K τ).IsRidge (d - τ.card) η ↔ K.IsRidge d (η ∪ τ) := by
    rw [isRidge_iff, isRidge_iff, mem_link_nonempty, card_union_of_disjoint hdis]
    exact ⟨fun ⟨⟨_, _, hK⟩, hc⟩ ↦ ⟨hK, by omega⟩,
      fun ⟨hK, hc⟩ ↦ ⟨⟨card_pos.mp (by omega), hdis, hK⟩, by omega⟩⟩
  have himg : K.incidentFacets d (η ∪ τ) =
      (fun ξ : Finset ι ↦ ξ ∪ τ) '' (link K τ).incidentFacets (d - τ.card) η := by
    ext σ; simp only [mem_incidentFacets_iff, mem_link_nonempty, Set.mem_image]
    constructor
    · rintro ⟨hσK, hsub, hσc⟩
      have hτσ : τ ⊆ σ := subset_union_right.trans hsub
      have hξc : (σ \ τ).card = d - τ.card + 1 := by rw [card_sdiff_of_subset hτσ, hσc]; omega
      exact ⟨σ \ τ, ⟨⟨card_pos.mp (by omega), sdiff_disjoint, by rwa [sdiff_union_of_subset hτσ]⟩,
        subset_sdiff.mpr ⟨subset_union_left.trans hsub, hdis⟩, hξc⟩, sdiff_union_of_subset hτσ⟩
    · rintro ⟨ξ, ⟨⟨_, hξdis, hξK⟩, hηξ, hξc⟩, rfl⟩
      exact ⟨hξK, union_subset_union hηξ Subset.rfl,
        by rw [card_union_of_disjoint hξdis, hξc]; omega⟩
  have hinj : Set.InjOn (fun ξ : Finset ι ↦ ξ ∪ τ)
      ((link K τ).incidentFacets (d - τ.card) η) := fun ξ₁ h₁ ξ₂ h₂ hEq ↦ by
    dsimp only at hEq
    have hd₁ := (mem_link_nonempty.mp (mem_incidentFacets_iff.mp h₁).1).2.1
    have hd₂ := (mem_link_nonempty.mp (mem_incidentFacets_iff.mp h₂).1).2.1
    rw [← union_sdiff_cancel_right hd₁, hEq, union_sdiff_cancel_right hd₂]
  rw [isBoundaryRidge_iff, isBoundaryRidge_iff, hrid, himg, hinj.encard_image]

/-- For any simplicial precomplex `K`, dimension `d`, and finset `τ` with `τ.card < d`, taking the
link of `τ` commutes with taking the pseudomanifold boundary at complementary dimension
`d - τ.card`. -/
theorem link_pseudomanifoldBoundary_eq {ι : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) {d : ℕ} {τ : Finset ι} (hcard : τ.card < d) :
    link (K.pseudomanifoldBoundary d) τ = (link K τ).pseudomanifoldBoundary (d - τ.card) := by
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_link_nonempty, mem_pseudomanifoldBoundary_iff, mem_pseudomanifoldBoundary_iff]
  refine ⟨fun ⟨hωne, hdis, _, ρ, hρ, hsub⟩ ↦ ?_, fun ⟨hωne, η, hη, hωη⟩ ↦ ?_⟩
  · have hτρ : τ ⊆ ρ := subset_union_right.trans hsub
    refine ⟨hωne, ρ \ τ, (isBoundaryRidge_link_iff hcard sdiff_disjoint).mpr
      (by rwa [sdiff_union_of_subset hτρ]),
      subset_sdiff.mpr ⟨subset_union_left.trans hsub, hdis⟩⟩
  · have hη_mem : η ∈ link K τ := (isRidge_iff.mp (isBoundaryRidge_iff.mp hη).1).1
    have hdis_η : Disjoint η τ := (mem_link_nonempty.mp hη_mem).2.1
    exact ⟨hωne, hdis_η.mono_left hωη, hωne.mono subset_union_left, η ∪ τ,
      (isBoundaryRidge_link_iff hcard hdis_η).mp hη, union_subset_union hωη Subset.rfl⟩

/-- Pushing a pseudomanifold boundary forward along an injective vertex map commutes with taking
the pseudomanifold boundary of the image complex. -/
theorem map_pseudomanifoldBoundary {ι κ : Type*} [DecidableEq κ]
    (K : PreAbstractSimplicialComplex ι) (d : ℕ) {f : ι → κ} (hf : Function.Injective f) :
    (K.pseudomanifoldBoundary d).map f = (K.map f).pseudomanifoldBoundary d := by
  classical
  have hbdry : ∀ ρ : Finset ι,
      (K.map f).IsBoundaryRidge d (ρ.image f) ↔ K.IsBoundaryRidge d ρ := fun ρ ↦ by
    have himg : (K.map f).incidentFacets d (ρ.image f) =
        (fun η : Finset ι ↦ η.image f) '' K.incidentFacets d ρ := by
      ext ξ; simp only [mem_incidentFacets_iff, mem_map_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨η, hηK, rfl⟩, hsub, hc⟩
        exact ⟨η, ⟨hηK, (image_subset_image_iff hf).mp hsub,
          by rwa [card_image_of_injective η hf] at hc⟩, rfl⟩
      · rintro ⟨η, ⟨hηK, hsub, hc⟩, rfl⟩
        exact ⟨⟨η, hηK, rfl⟩, image_subset_image hsub,
          by rw [card_image_of_injective η hf, hc]⟩
    have hrid : (K.map f).IsRidge d (ρ.image f) ↔ K.IsRidge d ρ := by
      rw [isRidge_iff, isRidge_iff, mem_map_iff, card_image_of_injective ρ hf]
      exact ⟨fun ⟨⟨η, hηK, hEq⟩, hc⟩ ↦ ⟨(image_injective hf hEq) ▸ hηK, hc⟩,
        fun ⟨hρK, hc⟩ ↦ ⟨⟨ρ, hρK, rfl⟩, hc⟩⟩
    rw [isBoundaryRidge_iff, isBoundaryRidge_iff, hrid, himg,
      (image_injective hf).injOn.encard_image]
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_map_iff, mem_pseudomanifoldBoundary_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨hτne, ρ, hρ, hτρ⟩ := mem_pseudomanifoldBoundary_iff.mp hτ
    exact ⟨hτne.image f, ρ.image f, (hbdry ρ).mpr hρ, image_subset_image hτρ⟩
  · rintro ⟨hωne, ξ, hξ, hsub⟩
    obtain ⟨ρ, -, rfl⟩ := mem_map_iff.mp (isRidge_iff.mp (isBoundaryRidge_iff.mp hξ).1).1
    obtain ⟨τ, hτρ, rfl⟩ := subset_image_iff.mp hsub
    exact ⟨τ, mem_pseudomanifoldBoundary_iff.mpr
      ⟨image_nonempty.mp hωne, ρ, (hbdry ρ).mp hξ, hτρ⟩, rfl⟩

private lemma eq_of_isPure_of_facets_iff {ι : Type*}
    {P Q : PreAbstractSimplicialComplex ι} {k : ℕ} (hP : P.IsPure k) (hQ : Q.IsPure k)
    (h : ∀ ρ : Finset ι, ρ.card = k + 1 → (ρ ∈ P ↔ ρ ∈ Q)) : P = Q :=
  le_antisymm
    (fun _ hτ ↦ let ⟨ρ, hρP, hsub, hc⟩ := hP.exists_coface hτ
      (Q.isRelLowerSet_faces ((h ρ hc).mp hρP)).2 hsub (P.isRelLowerSet_faces hτ).1)
    (fun _ hτ ↦ let ⟨ρ, hρQ, hsub, hc⟩ := hQ.exists_coface hτ
      (P.isRelLowerSet_faces ((h ρ hc).mpr hρQ)).2 hsub (Q.isRelLowerSet_faces hτ).1)

private lemma mem_pseudomanifoldBoundary_of_card_eq {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {ρ : Finset ι} (hc : ρ.card = d) :
    ρ ∈ K.pseudomanifoldBoundary d ↔ K.IsBoundaryRidge d ρ := by
  rw [mem_pseudomanifoldBoundary_iff]
  refine ⟨fun ⟨_, ρ', hρ', hsub⟩ ↦ ?_, fun hρ ↦ ?_⟩
  · have hc' : ρ'.card = d := (isRidge_iff.mp (isBoundaryRidge_iff.mp hρ').1).2
    exact eq_of_subset_of_card_le hsub (by rw [hc, hc']) ▸ hρ'
  · have hρK : ρ ∈ K := (isRidge_iff.mp (isBoundaryRidge_iff.mp hρ).1).1
    exact ⟨(K.isRelLowerSet_faces hρK).1, ρ, hρ, Subset.rfl⟩

private lemma isBoundaryRidge_stellarSubdivision_of_notMem {ι : Type*} [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} {σ ρ : Finset ι} {v : ι} {m : ℕ}
    (hpure : M.IsPure m) (hv : ({v} : Finset ι) ∉ M) (hvρ : v ∉ ρ) :
    (stellarSubdivision M σ v).IsBoundaryRidge m ρ ↔ M.IsBoundaryRidge m ρ ∧ ¬ σ ⊆ ρ := by
  by_cases hcond : M.IsRidge m ρ ∧ ¬ σ ⊆ ρ
  · obtain ⟨hρM, hnotσ⟩ := hcond
    obtain ⟨hρMK, hρMc⟩ := isRidge_iff.mp hρM
    have hρM' : (stellarSubdivision M σ v).IsRidge m ρ :=
      isRidge_iff.mpr ⟨(mem_stellarSubdivision_iff_of_notMem hvρ).mpr ⟨hρMK, hnotσ⟩, hρMc⟩
    let Φ : Finset ι → Finset ι := fun φ ↦ if σ ⊆ φ then insert v ρ else φ
    have himg : (stellarSubdivision M σ v).incidentFacets m ρ = Φ '' M.incidentFacets m ρ := by
      ext η; simp only [mem_incidentFacets_iff, Set.mem_image]
      constructor
      · rintro ⟨hηM', hρη, hηc⟩
        by_cases hvη : v ∈ η
        · have hηeq : insert v ρ = η := eq_of_subset_of_card_le (insert_subset hvη hρη)
            (by rw [card_insert_of_notMem hvρ, hρMc, hηc])
          have hρσM : ρ ∪ σ ∈ M := ((insert_mem_stellarSubdivision_iff hvρ).mp (hηeq ▸ hηM')).2
          obtain ⟨x, hxσ, hxρ⟩ := not_subset.mp hnotσ
          have hle1 : m + 1 ≤ (ρ ∪ σ).card := by
            have := card_le_card (insert_subset (mem_union_right ρ hxσ) subset_union_left)
            rw [card_insert_of_notMem hxρ, hρMc] at this; exact this
          have huc : (ρ ∪ σ).card = m + 1 := le_antisymm (hpure.card_le hρσM) hle1
          exact ⟨ρ ∪ σ, ⟨hρσM, subset_union_left, huc⟩, by simp [Φ, hηeq]⟩
        · obtain ⟨hηM, hnotση⟩ := (mem_stellarSubdivision_iff_of_notMem hvη).mp hηM'
          exact ⟨η, ⟨hηM, hρη, hηc⟩, by simp [Φ, hnotση]⟩
      · rintro ⟨φ, ⟨hφM, hρφ, hφc⟩, rfl⟩
        by_cases hσφ : σ ⊆ φ <;> simp only [Φ, hσφ, ↓reduceIte]
        · exact ⟨(insert_mem_stellarSubdivision_iff hvρ).mpr
            ⟨hnotσ, (M.isRelLowerSet_faces hφM).2 (union_subset hρφ hσφ)
              ((M.isRelLowerSet_faces hρMK).1.mono subset_union_left)⟩,
            subset_insert v ρ, by rw [card_insert_of_notMem hvρ, hρMc]⟩
        · exact ⟨(mem_stellarSubdivision_iff_of_notMem
            (notMem_of_singleton_notMem hv hφM)).mpr ⟨hφM, hσφ⟩, hρφ, hφc⟩
    have hinj : Set.InjOn Φ (M.incidentFacets m ρ) := fun φ₁ h₁ φ₂ h₂ hEq ↦ by
      obtain ⟨hφ₁M, hρφ₁, hφ₁c⟩ := mem_incidentFacets_iff.mp h₁
      obtain ⟨hφ₂M, hρφ₂, hφ₂c⟩ := mem_incidentFacets_iff.mp h₂
      by_cases hs₁ : σ ⊆ φ₁ <;> by_cases hs₂ : σ ⊆ φ₂ <;>
        simp only [Φ, hs₁, hs₂, ↓reduceIte] at hEq
      · obtain ⟨x, hxσ, hxρ⟩ := not_subset.mp hnotσ
        have heq1 : insert x ρ = φ₁ := eq_of_subset_of_card_le (insert_subset (hs₁ hxσ) hρφ₁)
          (by rw [card_insert_of_notMem hxρ, hρMc, hφ₁c])
        have heq2 : insert x ρ = φ₂ := eq_of_subset_of_card_le (insert_subset (hs₂ hxσ) hρφ₂)
          (by rw [card_insert_of_notMem hxρ, hρMc, hφ₂c])
        exact heq1.symm.trans heq2
      · exact absurd (hEq ▸ mem_insert_self v ρ) (notMem_of_singleton_notMem hv hφ₂M)
      · exact absurd (hEq.symm ▸ mem_insert_self v ρ) (notMem_of_singleton_notMem hv hφ₁M)
      · exact hEq
    rw [isBoundaryRidge_iff, isBoundaryRidge_iff, and_iff_left hnotσ,
      and_iff_right hρM', and_iff_right hρM, himg, hinj.encard_image]
  · refine iff_of_false (fun hb ↦ hcond ?_)
      (fun ⟨hb, hnotσ⟩ ↦ hcond ⟨(isBoundaryRidge_iff.mp hb).1, hnotσ⟩)
    obtain ⟨hρM', hc⟩ := isRidge_iff.mp (isBoundaryRidge_iff.mp hb).1
    obtain ⟨hρK, hnotσ⟩ := (mem_stellarSubdivision_iff_of_notMem hvρ).mp hρM'
    exact ⟨isRidge_iff.mpr ⟨hρK, hc⟩, hnotσ⟩

private lemma isBoundaryRidge_stellarSubdivision_insert {ι : Type*} [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} {σ β : Finset ι} {v : ι} {m : ℕ}
    (hm : 1 ≤ m) (hpure : M.IsPure m) (hv : ({v} : Finset ι) ∉ M)
    (hvβ : v ∉ β) (hβc : β.card = m - 1) :
    (stellarSubdivision M σ v).IsBoundaryRidge m (insert v β) ↔
      ¬ σ ⊆ β ∧ M.IsBoundaryRidge m (β ∪ σ) := by
  have hinsc : (insert v β).card = m := by rw [card_insert_of_notMem hvβ, hβc]; omega
  by_cases hmem : ¬ σ ⊆ β ∧ β ∪ σ ∈ M
  · obtain ⟨hnotσ, hβσM⟩ := hmem
    have hrid' : (stellarSubdivision M σ v).IsRidge m (insert v β) :=
      isRidge_iff.mpr ⟨(insert_mem_stellarSubdivision_iff hvβ).mpr ⟨hnotσ, hβσM⟩, hinsc⟩
    have hspos : 1 ≤ (σ \ β).card := card_pos.mpr (sdiff_nonempty.mpr hnotσ)
    have huc : (β ∪ σ).card = (m - 1) + (σ \ β).card := by
      rw [show β ∪ σ = β ∪ (σ \ β) by ext x; simp, card_union_of_disjoint disjoint_sdiff, hβc]
    have hule : (β ∪ σ).card ≤ m + 1 := hpure.card_le hβσM
    rcases (by omega : (σ \ β).card = 1 ∨ (σ \ β).card = 2) with hs1 | hs2
    · obtain ⟨a, ha⟩ := card_eq_one.mp hs1
      have ha_mem : a ∈ σ \ β := ha ▸ mem_singleton_self a
      obtain ⟨haσ, haβ⟩ := mem_sdiff.mp ha_mem
      have hρ_eq : β ∪ σ = insert a β := by
        rw [show β ∪ σ = β ∪ (σ \ β) by ext x; simp, ha, union_singleton]
      have hridM : M.IsRidge m (β ∪ σ) := isRidge_iff.mpr ⟨hβσM, by omega⟩
      let Ψ : Finset ι → Finset ι := fun φ ↦ insert v (φ.erase a)
      have himg : (stellarSubdivision M σ v).incidentFacets m (insert v β) =
          Ψ '' M.incidentFacets m (β ∪ σ) := by
        ext η; simp only [mem_incidentFacets_iff, Set.mem_image]
        constructor
        · rintro ⟨hηM', hsub, hηc⟩
          have hvη : v ∈ η := hsub (mem_insert_self v β)
          let α := η.erase v; have hvα : v ∉ α := notMem_erase v η
          have hη_eq : η = insert v α := (insert_erase hvη).symm
          have hβα : β ⊆ α := subset_erase.mpr ⟨(subset_insert v β).trans hsub, hvβ⟩
          have hαc : α.card = m := by rw [hη_eq, card_insert_of_notMem hvα] at hηc; omega
          obtain ⟨hnotσα, hασM⟩ := (insert_mem_stellarSubdivision_iff hvα).mp (hη_eq ▸ hηM')
          have haα : a ∉ α := fun ha_in ↦ hnotσα (fun x hx ↦
            if hxb : x ∈ β then hβα hxb
            else (mem_singleton.mp (ha ▸ mem_sdiff.mpr ⟨hx, hxb⟩)) ▸ ha_in)
          have hασ_eq : α ∪ σ = insert a α := Subset.antisymm
            (union_subset (subset_insert a α) (fun x hx ↦ if hxb : x ∈ β then
              mem_insert_of_mem (hβα hxb)
              else by
                have hxa : x = a := mem_singleton.mp (ha ▸ mem_sdiff.mpr ⟨hx, hxb⟩)
                exact hxa ▸ mem_insert_self a α))
            (insert_subset (mem_union_right α haσ) subset_union_left)
          refine ⟨insert a α, ⟨hασ_eq ▸ hασM, hρ_eq ▸ insert_subset_insert a hβα,
            by rw [card_insert_of_notMem haα, hαc]⟩, ?_⟩
          dsimp only [Ψ]; rw [erase_insert haα, hη_eq]
        · rintro ⟨φ, ⟨hφM, hsub, hφc⟩, rfl⟩
          have hvφ : v ∉ φ := notMem_of_singleton_notMem hv hφM
          have hv_er : v ∉ φ.erase a := fun h ↦ hvφ (mem_of_mem_erase h)
          have haφ : a ∈ φ := hsub (mem_union_right β haσ)
          have hβ_er : β ⊆ φ.erase a := subset_erase.mpr ⟨subset_union_left.trans hsub, haβ⟩
          have hunion : φ.erase a ∪ σ = φ :=
            (erase_union_of_mem haσ φ).trans (union_eq_left.mpr (subset_union_right.trans hsub))
          exact ⟨(insert_mem_stellarSubdivision_iff hv_er).mpr
            ⟨fun h ↦ notMem_erase a φ (h haσ), by rwa [hunion]⟩,
            insert_subset_insert v hβ_er,
            by rw [card_insert_of_notMem hv_er, card_erase_of_mem haφ, hφc]; omega⟩
      have hinj : Set.InjOn Ψ (M.incidentFacets m (β ∪ σ)) := fun φ₁ h₁ φ₂ h₂ hEq ↦ by
        obtain ⟨hφ₁M, hsub₁, -⟩ := mem_incidentFacets_iff.mp h₁
        obtain ⟨hφ₂M, hsub₂, -⟩ := mem_incidentFacets_iff.mp h₂
        have hv₁ : v ∉ φ₁.erase a := fun h ↦
          notMem_of_singleton_notMem hv hφ₁M (mem_of_mem_erase h)
        have hv₂ : v ∉ φ₂.erase a := fun h ↦
          notMem_of_singleton_notMem hv hφ₂M (mem_of_mem_erase h)
        have her : φ₁.erase a = φ₂.erase a := by
          rw [← erase_insert hv₁, show insert v (φ₁.erase a) = insert v (φ₂.erase a) from hEq,
            erase_insert hv₂]
        rw [← insert_erase (hsub₁ (mem_union_right β haσ)), her,
          insert_erase (hsub₂ (mem_union_right β haσ))]
      rw [isBoundaryRidge_iff, isBoundaryRidge_iff, and_iff_right hnotσ,
        and_iff_right hrid', and_iff_right hridM, himg, hinj.encard_image]
    · obtain ⟨u, w, huw, huw_eq⟩ := card_eq_two.mp hs2
      refine iff_of_false (fun hb ↦ ?_) (fun ⟨_, hb⟩ ↦ by
        have := (isRidge_iff.mp (isBoundaryRidge_iff.mp hb).1).2; omega)
      have hmem_pair : ∀ {x y : ι}, x ∈ σ \ β → y ∈ σ \ β → x ≠ y →
          insert v (insert x β) ∈ (stellarSubdivision M σ v).incidentFacets m (insert v β) := by
        intro x y hx hy hxy
        obtain ⟨hxσ, hxβ⟩ := mem_sdiff.mp hx
        obtain ⟨hyσ, hyβ⟩ := mem_sdiff.mp hy
        have hvx : v ≠ x := fun e ↦ hv (singleton_mem_of_mem hβσM (mem_union_right β (e ▸ hxσ)))
        have hv_ins : v ∉ insert x β := fun h ↦
          (mem_insert.mp h).elim hvx hvβ
        have hnot_ins : ¬ σ ⊆ insert x β := fun h ↦
          (mem_insert.mp (h hyσ)).elim hxy.symm hyβ
        have hunion_ins : insert x β ∪ σ = β ∪ σ := by
          rw [insert_union, insert_eq_self.mpr (mem_union_right β hxσ)]
        exact mem_incidentFacets_iff.mpr ⟨(insert_mem_stellarSubdivision_iff hv_ins).mpr
          ⟨hnot_ins, hunion_ins ▸ hβσM⟩, insert_subset_insert v (subset_insert x β),
          by rw [card_insert_of_notMem hv_ins, card_insert_of_notMem hxβ, hβc]; omega⟩
      have hu_in : u ∈ σ \ β := huw_eq ▸ mem_insert_self u {w}
      have hw_in : w ∈ σ \ β := huw_eq ▸ mem_insert_of_mem (mem_singleton_self w)
      have hpair_sub : ({insert v (insert u β), insert v (insert w β)} : Set (Finset ι)) ⊆
          (stellarSubdivision M σ v).incidentFacets m (insert v β) := by
        rintro η (rfl | rfl)
        · exact hmem_pair hu_in hw_in huw
        · exact hmem_pair hw_in hu_in huw.symm
      have hpair_ne : insert v (insert u β) ≠ insert v (insert w β) := fun h ↦ by
        have hu_mem : u ∈ insert v (insert w β) := h ▸ mem_insert_of_mem (mem_insert_self u β)
        have huv : u ≠ v := fun e ↦
          hv (singleton_mem_of_mem hβσM (mem_union_right β (e ▸ (mem_sdiff.mp hu_in).1)))
        rcases mem_insert.mp hu_mem with rfl | hu_wβ
        · exact huv rfl
        · exact (mem_insert.mp hu_wβ).elim huw (mem_sdiff.mp hu_in).2
      have h2le : (2 : ℕ∞) ≤ ((stellarSubdivision M σ v).incidentFacets m (insert v β)).encard := by
        simpa [Set.encard_pair hpair_ne] using Set.encard_mono hpair_sub
      rw [(isBoundaryRidge_iff.mp hb).2] at h2le
      exact absurd h2le (by decide)
  · refine iff_of_false
      (fun hb ↦ hmem ((insert_mem_stellarSubdivision_iff hvβ).mp
        (isRidge_iff.mp (isBoundaryRidge_iff.mp hb).1).1))
      (fun ⟨hnotσ, hb⟩ ↦ hmem ⟨hnotσ, (isRidge_iff.mp (isBoundaryRidge_iff.mp hb).1).1⟩)

/-- For a pure $m$-dimensional precomplex $M$ ($1 \le m$) and a fresh vertex $v$, taking the
$m$-dimensional pseudomanifold boundary commutes with stellar subdivision at any $\sigma$. -/
theorem pseudomanifoldBoundary_stellarSubdivision {ι : Type*} [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} {σ : Finset ι} {v : ι} {m : ℕ}
    (hm : 1 ≤ m) (hpure : M.IsPure m) (hv : ({v} : Finset ι) ∉ M) :
    (stellarSubdivision M σ v).pseudomanifoldBoundary m =
      stellarSubdivision (M.pseudomanifoldBoundary m) σ v := by
  have hv' : ({v} : Finset ι) ∉ M.pseudomanifoldBoundary m :=
    fun h ↦ hv (pseudomanifoldBoundary_le M m h)
  refine eq_of_isPure_of_facets_iff
    (isPure_pseudomanifoldBoundary (stellarSubdivision M σ v) hm)
    ((isPure_pseudomanifoldBoundary M hm).stellarSubdivision hv') fun ρ hρc ↦ ?_
  have hc : ρ.card = m := by omega
  rw [mem_pseudomanifoldBoundary_of_card_eq hc]
  by_cases hvρ : v ∈ ρ
  · have hv_er : v ∉ ρ.erase v := notMem_erase v ρ
    have herc : (ρ.erase v).card = m - 1 := by rw [card_erase_of_mem hvρ, hc]
    rw [← insert_erase hvρ, isBoundaryRidge_stellarSubdivision_insert hm hpure hv hv_er herc,
      insert_mem_stellarSubdivision_iff hv_er]
    refine and_congr_right fun hnotσ ↦ ⟨fun hb ↦ mem_pseudomanifoldBoundary_iff.mpr
      ⟨(M.isRelLowerSet_faces (isRidge_iff.mp (isBoundaryRidge_iff.mp hb).1).1).1,
        _, hb, Subset.rfl⟩, fun hmem ↦ ?_⟩
    obtain ⟨x, hxσ, hxρ⟩ := not_subset.mp hnotσ
    have hle1 : m ≤ (ρ.erase v ∪ σ).card := by
      have := card_le_card (insert_subset (mem_union_right (ρ.erase v) hxσ) subset_union_left)
      rw [card_insert_of_notMem hxρ, herc] at this; omega
    have hle2 : (ρ.erase v ∪ σ).card ≤ m := by
      have := (isPure_pseudomanifoldBoundary M hm).card_le hmem; omega
    exact (mem_pseudomanifoldBoundary_of_card_eq (le_antisymm hle2 hle1)).mp hmem
  · rw [isBoundaryRidge_stellarSubdivision_of_notMem hpure hv hvρ,
      mem_stellarSubdivision_iff_of_notMem hvρ, mem_pseudomanifoldBoundary_of_card_eq hc]

/-- Starring a pure $m$-complex ($1 \le m$) at an interior face $\sigma \notin \partial_m M$ leaves
its pseudomanifold boundary unchanged. -/
theorem pseudomanifoldBoundary_stellarSubdivision_of_notMem {ι : Type*} [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} {σ : Finset ι} {v : ι} {m : ℕ}
    (hm : 1 ≤ m) (hpure : M.IsPure m) (hσ : σ ∈ M) (hv : ({v} : Finset ι) ∉ M)
    (hnot : σ ∉ M.pseudomanifoldBoundary m) :
    (stellarSubdivision M σ v).pseudomanifoldBoundary m = M.pseudomanifoldBoundary m := by
  rw [pseudomanifoldBoundary_stellarSubdivision hm hpure hv]
  exact stellarSubdivision_eq_self_of_notMem
    (fun h ↦ hv (pseudomanifoldBoundary_le M m h)) (M.isRelLowerSet_faces hσ).1 hnot

private lemma stellarEquivalent_pseudomanifoldBoundary {ι : Type*} [DecidableEq ι]
    {A B : PreAbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (h : StellarEquivalent A B) (hA : A.IsPure m) :
    StellarEquivalent (A.pseudomanifoldBoundary m) (B.pseudomanifoldBoundary m) := by
  refine (h.induction_on
    (P := fun X Y ↦ (X.IsPure m ↔ Y.IsPure m) ∧
      (X.IsPure m → StellarEquivalent (X.pseudomanifoldBoundary m) (Y.pseudomanifoldBoundary m)))
    (fun X Y hM ↦ ⟨hM.stellarEquivalent.isPure_iff, fun hXp ↦ ?_⟩)
    (fun _ ↦ ⟨Iff.rfl, fun _ ↦ .refl _⟩)
    (fun _ _ ih ↦ ⟨ih.1.symm, fun hYp ↦ (ih.2 (ih.1.mpr hYp)).symm⟩)
    (fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, fun hXp ↦ (h1.2 hXp).trans (h2.2 (h1.1.mp hXp))⟩)).2 hA
  obtain ⟨σ, v, hσ, hv, rfl⟩ := isStellarMove_iff.mp hM
  by_cases hσb : σ ∈ X.pseudomanifoldBoundary m
  · rw [pseudomanifoldBoundary_stellarSubdivision hm hXp hv]
    exact stellarEquivalent_stellarSubdivision hσb (fun h ↦ hv (pseudomanifoldBoundary_le X m h))
  · rw [pseudomanifoldBoundary_stellarSubdivision_of_notMem hm hXp hσ hv hσb]

private lemma stellarEquivalentUpToRelabeling_pseudomanifoldBoundary {ι : Type*} [DecidableEq ι]
    {A B : PreAbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (h : StellarEquivalentUpToRelabeling A B) (hA : A.IsPure m) :
    StellarEquivalentUpToRelabeling
      (A.pseudomanifoldBoundary m) (B.pseudomanifoldBoundary m) := by
  refine (h.induction_on
    (P := fun X Y ↦ (X.IsPure m ↔ Y.IsPure m) ∧
      (X.IsPure m → StellarEquivalentUpToRelabeling
        (X.pseudomanifoldBoundary m) (Y.pseudomanifoldBoundary m)))
    (fun X Y f g he ↦ ⟨(isPure_map_iff f f.injective).symm.trans
      (he.isPure_iff.trans (isPure_map_iff g g.injective)), fun hXp ↦ ?_⟩)
    (fun _ ↦ ⟨Iff.rfl, fun _ ↦ .refl _⟩)
    (fun _ _ ih ↦ ⟨ih.1.symm, fun hYp ↦ (ih.2 (ih.1.mpr hYp)).symm⟩)
    (fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, fun hXp ↦ (h1.2 hXp).trans (h2.2 (h1.1.mp hXp))⟩)).2 hA
  have hse := stellarEquivalent_pseudomanifoldBoundary hm he
    ((isPure_map_iff f f.injective).mpr hXp)
  rw [← map_pseudomanifoldBoundary X m f.injective,
    ← map_pseudomanifoldBoundary Y m g.injective] at hse
  exact StellarEquivalentUpToRelabeling.of_common_relabeling f g hse

/-- For $1 \le m$, the pseudomanifold boundary $\partial_m B$ of a combinatorial $m$-ball $B$ is a
combinatorial $(m - 1)$-sphere. -/
theorem IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary {ι : Type*} [DecidableEq ι]
    {B : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hB : IsCombinatorialBall B m) (hm : 1 ≤ m) :
    IsCombinatorialSphere (B.pseudomanifoldBoundary m) (m - 1) := by
  obtain ⟨V, hV, he⟩ := isCombinatorialBall_iff.mp hB
  have hse := stellarEquivalentUpToRelabeling_pseudomanifoldBoundary hm he hB.isPure
  rw [pseudomanifoldBoundary_simplex hm hV] at hse
  exact IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling hse
    (isCombinatorialSphere_simplexBoundary (by omega))

/-- In a combinatorial $d$-manifold $K$ ($1 \le d$), a face $\tau \in K$ with
$\lvert\tau\rvert \le d$ lies in $\partial_d K$ if and only if its link $\mathrm{lk}_K(\tau)$ is a
combinatorial $(d - \lvert\tau\rvert)$-ball. -/
theorem IsCombinatorialManifold.mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link
    {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {τ : Finset ι} {d : ℕ}
    (hK : IsCombinatorialManifold K d) (hd : 1 ≤ d) (hτ : τ ∈ K) (hcard : τ.card ≤ d) :
    τ ∈ K.pseudomanifoldBoundary d ↔ IsCombinatorialBall (link K τ) (d - τ.card) := by
  have hball_imp : IsCombinatorialBall (link K τ) (d - τ.card) →
      τ ∈ K.pseudomanifoldBoundary d := fun hb ↦ by
    rcases eq_or_lt_of_le hcard with hc | hlt
    · rw [hc, Nat.sub_self] at hb
      have hrid : K.IsRidge d τ := isRidge_iff.mpr ⟨hτ, hc⟩
      exact (mem_pseudomanifoldBoundary_of_card_eq hc).mpr
        (isBoundaryRidge_iff.mpr ⟨hrid,
          incidentFacets_encard_eq_one_of_isCombinatorialBall_zero hrid hb⟩)
    · have hne_bot : link (K.pseudomanifoldBoundary d) τ ≠ ⊥ := by
        rw [link_pseudomanifoldBoundary_eq K hlt]
        exact
          (IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hb (by omega)).ne_bot
      obtain ⟨ω, hω, -⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hne_bot)
      exact ((K.pseudomanifoldBoundary d).isRelLowerSet_faces (mem_link_nonempty.mp hω).2.2).2
        subset_union_right (K.isRelLowerSet_faces hτ).1
  have hsphere_imp : IsCombinatorialSphere (link K τ) (d - τ.card) →
      τ ∉ K.pseudomanifoldBoundary d := fun hs hmem ↦ by
    rcases eq_or_lt_of_le hcard with hc | hlt
    · rw [hc, Nat.sub_self] at hs
      have hb := isBoundaryRidge_iff.mp ((mem_pseudomanifoldBoundary_of_card_eq hc).mp hmem)
      have h2 := incidentFacets_encard_eq_two_of_isCombinatorialSphere_zero
        (isRidge_iff.mpr ⟨hτ, hc⟩) hs
      exact absurd (hb.2.symm.trans h2) (by decide)
    · have hbot : link (K.pseudomanifoldBoundary d) τ = ⊥ := by
        rw [link_pseudomanifoldBoundary_eq K hlt]
        exact (isClosedWeakPseudomanifold_iff.mp hs.isClosedWeakPseudomanifold).2
      have htop := ((isPure_pseudomanifoldBoundary K hd).link_eq_bot_iff hmem).mp hbot
      omega
  refine ⟨fun hmem ↦ ?_, hball_imp⟩
  exact (IsCombinatorialManifold.link_isCombinatorialSphere_or_isCombinatorialBall
    hK hτ hcard).resolve_left fun hs ↦ hsphere_imp hs hmem

/-- In a combinatorial $d$-manifold $K$ ($1 \le d$), a face $\tau \in K$ with
$\lvert\tau\rvert \le d$ avoids $\partial_d K$ if and only if its link $\mathrm{lk}_K(\tau)$ is a
combinatorial $(d - \lvert\tau\rvert)$-sphere. -/
theorem IsCombinatorialManifold.notMem_pseudomanifoldBoundary_iff_isCombinatorialSphere_link
    {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {τ : Finset ι} {d : ℕ}
    (hK : IsCombinatorialManifold K d) (hd : 1 ≤ d) (hτ : τ ∈ K) (hcard : τ.card ≤ d) :
    τ ∉ K.pseudomanifoldBoundary d ↔ IsCombinatorialSphere (link K τ) (d - τ.card) := by
  rw [IsCombinatorialManifold.mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link
    hK hd hτ hcard]
  exact ⟨fun hnb ↦
    (IsCombinatorialManifold.link_isCombinatorialSphere_or_isCombinatorialBall
      hK hτ hcard).resolve_right hnb,
    fun hs hb ↦ hs.not_isCombinatorialBall hb⟩

/-- For any combinatorial $d$-manifold $K$ with $1 \le d$, the pseudomanifold boundary
$\partial_d K$ is a combinatorial $(d - 1)$-manifold. -/
theorem IsCombinatorialManifold.isCombinatorialManifold_pseudomanifoldBoundary
    {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : IsCombinatorialManifold K d) (hd : 1 ≤ d) :
    IsCombinatorialManifold (K.pseudomanifoldBoundary d) (d - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  cases m with
  | zero =>
    exact isCombinatorialManifold_zero_iff.mpr fun v hv ↦
      ((isPure_pseudomanifoldBoundary K hd).link_eq_bot_iff hv).mpr (card_singleton v)
  | succ k =>
    refine isCombinatorialManifold_succ_iff.mpr fun v hv ↦ Or.inl ?_
    have hvK : ({v} : Finset ι) ∈ K := pseudomanifoldBoundary_le K (k + 2) hv
    have hb : IsCombinatorialBall (link K {v}) (k + 1) := by
      simpa using
        (IsCombinatorialManifold.mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link
          hK hd hvK (by simp)).mp hv
    rw [link_pseudomanifoldBoundary_eq K (by simp : ({v} : Finset ι).card < k + 2)]
    simpa using IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hb (by omega)

/-- For any combinatorial $d$-manifold $K$ with $1 \le d$, the boundary of its pseudomanifold
boundary vanishes: $\partial_{d - 1}(\partial_d K) = \bot$. -/
theorem IsCombinatorialManifold.pseudomanifoldBoundary_pseudomanifoldBoundary
    {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : IsCombinatorialManifold K d) (hd : 1 ≤ d) :
    (K.pseudomanifoldBoundary d).pseudomanifoldBoundary (d - 1) = ⊥ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  cases m with
  | zero =>
    exact pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ ↦
      not_isRidge_zero (K.pseudomanifoldBoundary 1) ρ (isBoundaryRidge_iff.mp hρ).1
  | succ k =>
    refine eq_bot_iff.mpr fun τ hτ ↦ ?_
    obtain ⟨v, hvτ⟩ := (((K.pseudomanifoldBoundary (k + 2)).pseudomanifoldBoundary (k + 1)
      ).isRelLowerSet_faces hτ).1
    have hv_bdry2 : ({v} : Finset ι) ∈
        (K.pseudomanifoldBoundary (k + 2)).pseudomanifoldBoundary (k + 1) :=
      singleton_mem_of_mem hτ hvτ
    have hv_bdry1 : ({v} : Finset ι) ∈ K.pseudomanifoldBoundary (k + 2) :=
      pseudomanifoldBoundary_le _ (k + 1) hv_bdry2
    have hvK : ({v} : Finset ι) ∈ K := pseudomanifoldBoundary_le K (k + 2) hv_bdry1
    have hb : IsCombinatorialBall (link K {v}) (k + 1) := by
      simpa using
        (IsCombinatorialManifold.mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link
          hK hd hvK (by simp)).mp hv_bdry1
    have hs : IsCombinatorialSphere (link (K.pseudomanifoldBoundary (k + 2)) {v}) k := by
      rw [link_pseudomanifoldBoundary_eq K (by simp : ({v} : Finset ι).card < k + 2)]
      simpa using IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hb (by omega)
    have hM_bdry := IsCombinatorialManifold.isCombinatorialManifold_pseudomanifoldBoundary hK hd
    exact
      (IsCombinatorialManifold.notMem_pseudomanifoldBoundary_iff_isCombinatorialSphere_link
        hM_bdry (by omega) hv_bdry1 (by simp)).mpr (by simpa using hs) hv_bdry2

/-- For any combinatorial $d$-manifold $K$ with $1 \le d$, its pseudomanifold boundary
$\partial_d K$ is a closed weak $(d - 1)$-pseudomanifold. -/
theorem IsCombinatorialManifold.isClosedWeakPseudomanifold_pseudomanifoldBoundary
    {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : IsCombinatorialManifold K d) (hd : 1 ≤ d) :
    (K.pseudomanifoldBoundary d).IsClosedWeakPseudomanifold (d - 1) :=
  isClosedWeakPseudomanifold_iff.mpr
    ⟨IsCombinatorialManifold.isWeakPseudomanifold
      (IsCombinatorialManifold.isCombinatorialManifold_pseudomanifoldBoundary hK hd),
      IsCombinatorialManifold.pseudomanifoldBoundary_pseudomanifoldBoundary hK hd⟩

end PseudomanifoldAndBoundary

/-! ### 4. Concrete `[Nontrivial]` witnesses on `Fin 3` -/

section Witnesses

/-- Concrete witness on `Fin 3`: `simplex univ` is a combinatorial $2$-manifold of Euler
characteristic $1$ whose pseudomanifold boundary `simplexBoundary univ` is nonempty and is itself a
closed combinatorial $1$-manifold. -/
private theorem combinatorialBoundary_simplex_fin_three_witness :
    IsCombinatorialManifold (simplex (Finset.univ : Finset (Fin 3))) 2 ∧
      (simplex (Finset.univ : Finset (Fin 3))).pseudomanifoldBoundary 2 =
        simplexBoundary Finset.univ ∧
      (simplex (Finset.univ : Finset (Fin 3))).pseudomanifoldBoundary 2 ≠ ⊥ ∧
      IsCombinatorialManifold
        ((simplex (Finset.univ : Finset (Fin 3))).pseudomanifoldBoundary 2) 1 ∧
      ((simplex (Finset.univ : Finset (Fin 3))).pseudomanifoldBoundary 2
        ).pseudomanifoldBoundary 1 = ⊥ ∧
      (simplex (Finset.univ : Finset (Fin 3))).eulerChar = 1 := by
  have hB : IsCombinatorialBall (simplex (Finset.univ : Finset (Fin 3))) 2 :=
    isCombinatorialBall_simplex (by decide)
  have hM : IsCombinatorialManifold (simplex (Finset.univ : Finset (Fin 3))) 2 :=
    IsCombinatorialBall.isCombinatorialManifold hB
  exact ⟨hM, pseudomanifoldBoundary_simplex (by decide) (by decide),
    (IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hB (by decide)).ne_bot,
    IsCombinatorialManifold.isCombinatorialManifold_pseudomanifoldBoundary hM (by decide),
    IsCombinatorialManifold.pseudomanifoldBoundary_pseudomanifoldBoundary hM (by decide),
    IsCombinatorialBall.eulerChar_eq_one hB⟩

/-- Concrete witness on `Fin 3`: `simplexBoundary univ` is a combinatorial $1$-manifold with empty
pseudomanifold boundary (`IsClosedWeakPseudomanifold _ 1`) and Euler characteristic $0$. -/
private theorem combinatorialBoundary_simplexBoundary_fin_three_witness :
    IsCombinatorialManifold (simplexBoundary (Finset.univ : Finset (Fin 3))) 1 ∧
      (simplexBoundary (Finset.univ : Finset (Fin 3))).pseudomanifoldBoundary 1 = ⊥ ∧
      (simplexBoundary (Finset.univ : Finset (Fin 3))).IsClosedWeakPseudomanifold 1 ∧
      (simplexBoundary (Finset.univ : Finset (Fin 3))).eulerChar = 0 := by
  have hS : IsCombinatorialSphere (simplexBoundary (Finset.univ : Finset (Fin 3))) 1 :=
    isCombinatorialSphere_simplexBoundary (by decide)
  exact ⟨hS.isCombinatorialManifold,
    (isClosedWeakPseudomanifold_iff.mp hS.isClosedWeakPseudomanifold).2,
    hS.isClosedWeakPseudomanifold,
    by rw [IsCombinatorialSphere.eulerChar_eq hS]; norm_num⟩

end Witnesses

end PaperLib.PreAbstractSimplicialComplex

open AbstractSimplicialComplex

namespace PaperLib.AbstractSimplicialComplex

open PaperLib.PreAbstractSimplicialComplex

section Lifts

variable {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d : ℕ}

/-- Every abstract simplicial complex whose underlying precomplex is a combinatorial $d$-manifold
is a weak $d$-pseudomanifold. -/
theorem isWeakPseudomanifold_of_isCombinatorialManifold
    (hK : IsCombinatorialManifold K.toPreAbstractSimplicialComplex d) :
    K.IsWeakPseudomanifold d :=
  isWeakPseudomanifold_iff.mpr (IsCombinatorialManifold.isWeakPseudomanifold hK)

/-- For an abstract simplicial complex whose underlying precomplex is a combinatorial $d$-manifold
($1 \le d$), its pseudomanifold boundary $\partial_d K$ is a combinatorial $(d - 1)$-manifold. -/
theorem isCombinatorialManifold_pseudomanifoldBoundary
    (hK : IsCombinatorialManifold K.toPreAbstractSimplicialComplex d) (hd : 1 ≤ d) :
    IsCombinatorialManifold (K.pseudomanifoldBoundary d) (d - 1) := by
  rw [AbstractSimplicialComplex.pseudomanifoldBoundary_def]
  exact IsCombinatorialManifold.isCombinatorialManifold_pseudomanifoldBoundary hK hd

/-- For an abstract simplicial complex whose underlying precomplex is a combinatorial $d$-manifold
($1 \le d$), the iterated pseudomanifold boundary $\partial_{d - 1}(\partial_d K)$ is empty. -/
theorem pseudomanifoldBoundary_pseudomanifoldBoundary
    (hK : IsCombinatorialManifold K.toPreAbstractSimplicialComplex d) (hd : 1 ≤ d) :
    (K.pseudomanifoldBoundary d).pseudomanifoldBoundary (d - 1) = ⊥ := by
  rw [AbstractSimplicialComplex.pseudomanifoldBoundary_def]
  exact IsCombinatorialManifold.pseudomanifoldBoundary_pseudomanifoldBoundary hK hd

/-- For an abstract simplicial complex whose underlying precomplex is a combinatorial $d$-manifold
($1 \le d$), its pseudomanifold boundary $\partial_d K$ is a closed weak
$(d - 1)$-pseudomanifold. -/
theorem isClosedWeakPseudomanifold_pseudomanifoldBoundary
    (hK : IsCombinatorialManifold K.toPreAbstractSimplicialComplex d) (hd : 1 ≤ d) :
    (K.pseudomanifoldBoundary d).IsClosedWeakPseudomanifold (d - 1) := by
  rw [AbstractSimplicialComplex.pseudomanifoldBoundary_def]
  exact IsCombinatorialManifold.isClosedWeakPseudomanifold_pseudomanifoldBoundary hK hd

end Lifts

end PaperLib.AbstractSimplicialComplex
