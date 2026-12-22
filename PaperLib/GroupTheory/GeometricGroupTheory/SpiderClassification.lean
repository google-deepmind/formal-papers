module

public import PaperLib.GroupTheory.GeometricGroupTheory.SpiderDecomposition

import Mathlib.Data.Finset.Max

/-!
# Classification of Almost Isomorphisms for Spider Unfolding Trees

This module proves the bidirectional graph-monoid classification of almost isomorphisms for
unfolding trees of rooted multi-component and single-component spider products, together with
hypothesis-sharpness witnesses:

1. **Multi-spider classification (`Quiver.almostIsomorphicUnfoldingTrees_multiSpider_iff`)**:
   two rooted multi-component spider products `MultiSpiderGraph G₁ ρ₁` and
   `MultiSpiderGraph G₂ ρ₂` whose components `G₁ i` and `G₂ j` are nonempty, finite, source-free,
   sink-free, and weakly connected with `IsNonRedundant (DisjointUnionQuiver G₁)` and
   `IsNonRedundant (DisjointUnionQuiver G₂)` have almost isomorphic unfolding trees if and only if
   there exist a component index equivalence `eIdx : Fin n₁ ≃ Fin n₂` and quiver isomorphisms
   `eComp i : Quiver.Equiv (G₁ i) (G₂ (eIdx i))` matching attaching sums in
   `Quiver.GraphMonoid (G₂ (eIdx i))`.
2. **Single-spider classification (`Quiver.almostIsomorphicUnfoldingTrees_spiderGraph_iff`)**:
   specialization to `n = 1` (`SpiderGraph V₁ γ₁` and `SpiderGraph V₂ γ₂`).
3. **Sharpness witnesses**:
   * `Quiver.exists_spiderGraph_almostIsomorphic_nonIso_without_isSourceFree`: omitting
     `IsSourceFree` allows non-isomorphic components `V₁ ≄q V₂` to yield almost isomorphic spider
     unfolding trees.
   * `Quiver.exists_spiderGraph_not_isNonRedundant_with_complRoot_isNonRedundant`:
     non-redundancy of `V` does not imply non-redundancy of `SpiderGraph V γ`.

## Main declarations

* `Quiver.almostIsomorphicUnfoldingTrees_multiSpider_iff`
* `Quiver.almostIsomorphicUnfoldingTrees_spiderGraph_iff`
* `Quiver.exists_spiderGraph_almostIsomorphic_nonIso_without_isSourceFree`
* `Quiver.exists_spiderGraph_not_isNonRedundant_with_complRoot_isNonRedundant`

## Source notes

None.

## References

* Roman Gorazd, *Cocompact unfolding trees*, arXiv:2507.07503 (2025) (source licensed under CC
  BY 4.0).
-/

public section

universe u u₁ u₂ v v₁ v₂ w

namespace Quiver

/-! ### 1. Unfolding Equivalence Matching and Frontier Graph-Monoid Invariance -/

section ClassificationHelpers

private def complEmptyEquivC (T : Type u) [Quiver.{v} T] :
    Quiver.Equiv (ComplSubquiver ((∅ : Finset T) : Set T)) T where
  objEquiv :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  homEquiv := _root_.Equiv.refl _

private def multiSpiderCompPathC {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) (i : Fin n) {a : G i} :
    ∀ {b : G i}, Path a b → Path (MultiSpiderGraph.comp i a : MultiSpiderGraph G ρ) (.comp i b)
  | _, .nil => .nil
  | _, .cons q e => (multiSpiderCompPathC ρ i q).cons ⟨rfl, e⟩

private lemma path_long_to_of_isSourceFree {V : Type u} [Quiver.{v} V]
    (hSrc : IsSourceFree V) :
    ∀ (k : ℕ) (b : V), ∃ (a : V) (p : Path a b), p.length = k
  | 0, b => ⟨b, .nil, rfl⟩
  | k + 1, b => by
    obtain ⟨⟨mid, e⟩⟩ := hSrc b
    obtain ⟨a, p, hp⟩ := path_long_to_of_isSourceFree hSrc k mid
    exact ⟨a, p.cons e, by simp [hp]⟩

private lemma multiSpiderCompPathC_length {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) (i : Fin n) {a : G i} :
    ∀ {b : G i} (p : Path a b), (multiSpiderCompPathC ρ i p).length = p.length
  | _, .nil => rfl
  | _, .cons q _ => congrArg Nat.succ (multiSpiderCompPathC_length ρ i q)

private lemma multiSpider_target_ne_root {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} {ρ : ∀ i : Fin n, Fin (m i) → G i}
    {q : UnfoldingVertex (MultiSpiderGraph.root : MultiSpiderGraph G ρ)}
    (hq : q ≠ unfoldingRoot (MultiSpiderGraph.root : MultiSpiderGraph G ρ)) :
    q.target ≠ .root := by
  rcases q with ⟨tar, p⟩
  cases p with
  | nil => exact (hq rfl).elim
  | @cons b _ _ e =>
    intro htar; subst htar
    cases b with
    | root => exact PEmpty.elim (e : PEmpty)
    | comp _ _ => exact PEmpty.elim (e : PEmpty)

private def multiSpiderNonRootToDU {n : ℕ} {G : Fin n → Type u}
    {m : Fin n → ℕ} {ρ : ∀ i : Fin n, Fin (m i) → G i} :
    (x : MultiSpiderGraph G ρ) → x ≠ .root → DisjointUnionQuiver G
  | .root, h => (h rfl).elim
  | .comp i u, _ => ⟨i, u⟩

private noncomputable def unfoldingEquivNonRootToDU {n : ℕ} {G : Fin n → Type u}
    [∀ i, Quiver.{v} (G i)] {m : Fin n → ℕ} {ρ : ∀ i : Fin n, Fin (m i) → G i}
    (x : MultiSpiderGraph G ρ) (hx : x ≠ .root) :
    RootedEquiv (UnfoldingVertex x) (unfoldingRoot x)
      (UnfoldingVertex (multiSpiderNonRootToDU x hx))
      (unfoldingRoot (multiSpiderNonRootToDU x hx)) := by
  cases x with
  | root => exact (hx rfl).elim
  | comp i u =>
    exact (MultiSpiderGraph.unfoldingEquivComp G ρ i u).symm.trans
      (DisjointUnionQuiver.unfoldingEquivIncl G i u)

private lemma multiSpider_exists_unfolding_ge {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i)
    (hRoot : RootedConnected (MultiSpiderGraph.root : MultiSpiderGraph G ρ))
    (hSrc : ∀ i, IsSourceFree (G i)) (N : ℕ) (a : DisjointUnionQuiver G) :
    ∃ p : UnfoldingVertex (MultiSpiderGraph.root : MultiSpiderGraph G ρ),
      N ≤ p.path.length ∧ p.target = .comp a.idx a.val := by
  obtain ⟨u₀, π_i, hlen⟩ := path_long_to_of_isSourceFree (hSrc a.idx) N a.val
  obtain ⟨π_r⟩ := hRoot.nonempty_path (.comp a.idx u₀)
  refine ⟨⟨.comp a.idx a.val, π_r.comp (multiSpiderCompPathC ρ a.idx π_i)⟩, ?_, rfl⟩
  rw [Path.length_comp, multiSpiderCompPathC_length, hlen]
  omega

private lemma unfoldingSubtreeEquivOfStar {A : Type u₁} {B : Type u₂}
    [Quiver.{v₁} A] [Quiver.{v₂} B] {u : A} {w : B}
    (e : RootedEquiv (UnfoldingVertex u) (unfoldingRoot u)
      (UnfoldingVertex w) (unfoldingRoot w))
    (s : Star u) :
    Nonempty (RootedEquiv (UnfoldingVertex s.1) (unfoldingRoot s.1)
      (UnfoldingVertex (unfoldingRootHomStarEquiv e s).1)
      (unfoldingRoot (unfoldingRootHomStarEquiv e s).1)) := by
  let K₁ : Finset (UnfoldingVertex u) := ∅
  let K₂ : Finset (UnfoldingVertex w) := ∅
  let e' : Quiver.Equiv (ComplSubquiver (K₁ : Set (UnfoldingVertex u)))
      (ComplSubquiver (K₂ : Set (UnfoldingVertex w))) :=
    ((complEmptyEquivC (UnfoldingVertex u)).comp e.toEquiv).comp
      (complEmptyEquivC (UnfoldingVertex w)).symm
  exact path_of_complSubquiver_equiv_reach isPrefixClosed_empty isPrefixClosed_empty e'
    ⟨⟨s.1, Path.nil.cons s.2⟩, by simp⟩

private lemma star_eq_mk_of_homOfEq {A : Type u₁} [Quiver.{v₁} A]
    {a b c : A} (hbc : b = c) (α : a ⟶ b) :
    (⟨c, homOfEq α rfl hbc⟩ : Star a) = ⟨b, α⟩ := by
  subst hbc; rfl

private noncomputable def equivOfNonRedundantUnfoldingMatch {A : Type u₁} {B : Type u₂}
    [Quiver.{v₁} A] [Quiver.{v₂} B]
    (hNRA : IsNonRedundant A) (hNRB : IsNonRedundant B)
    (hForw : ∀ a : A, ∃ b : B,
      Nonempty (RootedEquiv (UnfoldingVertex a) (unfoldingRoot a)
        (UnfoldingVertex b) (unfoldingRoot b)))
    (hBack : ∀ b : B, ∃ a : A,
      Nonempty (RootedEquiv (UnfoldingVertex a) (unfoldingRoot a)
        (UnfoldingVertex b) (unfoldingRoot b))) :
    Quiver.Equiv A B := by
  classical
  let f : A → B := fun a ↦ (hForw a).choose
  let g : B → A := fun b ↦ (hBack b).choose
  have ef (a : A) : RootedEquiv (UnfoldingVertex a) (unfoldingRoot a)
      (UnfoldingVertex (f a)) (unfoldingRoot (f a)) := (hForw a).choose_spec.some
  have eg (b : B) : RootedEquiv (UnfoldingVertex (g b)) (unfoldingRoot (g b))
      (UnfoldingVertex b) (unfoldingRoot b) := (hBack b).choose_spec.some
  have hleft : Function.LeftInverse g f := fun a ↦
    (isNonRedundant_iff_unfolding_injective A).mp hNRA _ _ ⟨(eg (f a)).trans (ef a).symm⟩
  have hright : Function.RightInverse g f := fun b ↦
    (isNonRedundant_iff_unfolding_injective B).mp hNRB _ _ ⟨(ef (g b)).symm.trans (eg b)⟩
  let eqStar (a : A) : Star a ≃ Star (f a) := unfoldingRootHomStarEquiv (ef a)
  have htar (a : A) (s : Star a) : (eqStar a s).1 = f s.1 :=
    (isNonRedundant_iff_unfolding_injective B).mp hNRB _ _
      ⟨(unfoldingSubtreeEquivOfStar (ef a) s).some.symm.trans (ef s.1)⟩
  have hsymTar (a a' : A) (β : f a ⟶ f a') : ((eqStar a).symm ⟨f a', β⟩).1 = a' := by
    let s := (eqStar a).symm ⟨f a', β⟩
    have hs : eqStar a s = ⟨f a', β⟩ := (eqStar a).apply_symm_apply ⟨f a', β⟩
    have htar_s : f s.1 = f a' := (htar a s).symm.trans (congrArg Sigma.fst hs)
    exact (hleft.injective htar_s)
  refine
    { objEquiv := ⟨f, g, hleft, hright⟩
      homEquiv := fun {a a'} ↦
        { toFun := fun α ↦ homOfEq (eqStar a ⟨a', α⟩).2 rfl (htar a ⟨a', α⟩)
          invFun := fun β ↦ homOfEq ((eqStar a).symm ⟨f a', β⟩).2 rfl (hsymTar a a' β)
          left_inv := fun α ↦ by
            let β := homOfEq (eqStar a ⟨a', α⟩).2 rfl (htar a ⟨a', α⟩)
            have hs1 : (⟨f a', β⟩ : Star (f a)) = eqStar a ⟨a', α⟩ :=
              star_eq_mk_of_homOfEq (htar a ⟨a', α⟩) (eqStar a ⟨a', α⟩).2
            have hinv : (eqStar a).symm ⟨f a', β⟩ = ⟨a', α⟩ := by
              rw [hs1]; exact (eqStar a).left_inv ⟨a', α⟩
            have h2 : (⟨a', homOfEq ((eqStar a).symm ⟨f a', β⟩).2 rfl (hsymTar a a' β)⟩ :
                Star a) = (eqStar a).symm ⟨f a', β⟩ :=
              star_eq_mk_of_homOfEq (hsymTar a a' β) ((eqStar a).symm ⟨f a', β⟩).2
            exact eq_of_heq (Sigma.ext_iff.mp (h2.trans hinv)).2
          right_inv := fun β ↦ by
            let α := homOfEq ((eqStar a).symm ⟨f a', β⟩).2 rfl (hsymTar a a' β)
            have h2 : (⟨a', α⟩ : Star a) = (eqStar a).symm ⟨f a', β⟩ :=
              star_eq_mk_of_homOfEq (hsymTar a a' β) ((eqStar a).symm ⟨f a', β⟩).2
            have h3 : eqStar a ⟨a', α⟩ = ⟨f a', β⟩ := by
              rw [h2]; exact (eqStar a).right_inv ⟨f a', β⟩
            have h1 : (⟨f a', homOfEq (eqStar a ⟨a', α⟩).2 rfl (htar a ⟨a', α⟩)⟩ :
                Star (f a)) = eqStar a ⟨a', α⟩ :=
              star_eq_mk_of_homOfEq (htar a ⟨a', α⟩) (eqStar a ⟨a', α⟩).2
            exact eq_of_heq (Sigma.ext_iff.mp (h1.trans h3)).2 } }

private lemma symmPath_idx_eq {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {a b : DisjointUnionQuiver G} (p : @Path (Symmetrify (DisjointUnionQuiver G)) _ a b) :
    a.idx = b.idx := by
  induction p with
  | nil => rfl
  | @cons _ _ _ e ih =>
    rcases e with f | f
    · exact ih.trans f.1
    · exact ih.trans f.1.symm

private def symmLiftDisjoint {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    (i : Fin n) {x : G i} :
    ∀ {y : G i}, @Path (Symmetrify (G i)) _ x y →
      @Path (Symmetrify (DisjointUnionQuiver G)) _ ⟨i, x⟩ ⟨i, y⟩
  | _, .nil => .nil
  | _, .cons q (Sum.inl f) => (symmLiftDisjoint i q).cons (Sum.inl ⟨rfl, f⟩)
  | _, .cons q (Sum.inr f) => (symmLiftDisjoint i q).cons (Sum.inr ⟨rfl, f⟩)

private def symmMapEquiv {A : Type u₁} {B : Type u₂} [Quiver.{v₁} A] [Quiver.{v₂} B]
    (φ : Quiver.Equiv A B) : Symmetrify A ⥤q Symmetrify B where
  obj := φ.objEquiv
  map := fun | Sum.inl f => Sum.inl (φ.homEquiv f) | Sum.inr f => Sum.inr (φ.homEquiv f)

private noncomputable def splitDisjointUnionEquiv {n₁ n₂ : ℕ}
    {G₁ : Fin n₁ → Type u₁} {G₂ : Fin n₂ → Type u₂}
    [∀ i, Quiver.{v₁} (G₁ i)] [∀ j, Quiver.{v₂} (G₂ j)]
    (hNE₁ : ∀ i, Nonempty (G₁ i)) (hNE₂ : ∀ j, Nonempty (G₂ j))
    (hW₁ : ∀ i, Subsingleton (WeaklyConnectedComponent (G₁ i)))
    (hW₂ : ∀ j, Subsingleton (WeaklyConnectedComponent (G₂ j)))
    (eD : Quiver.Equiv (DisjointUnionQuiver G₁) (DisjointUnionQuiver G₂)) :
    Σ' (eIdx : Fin n₁ ≃ Fin n₂) (eComp : ∀ i : Fin n₁, Quiver.Equiv (G₁ i) (G₂ (eIdx i))),
      ∀ (i : Fin n₁) (u : G₁ i), eD.objEquiv ⟨i, u⟩ = ⟨eIdx i, (eComp i).objEquiv u⟩ := by
  have hConst₁ (i : Fin n₁) (x y : G₁ i) :
      (eD.objEquiv ⟨i, x⟩).idx = (eD.objEquiv ⟨i, y⟩).idx := by
    obtain ⟨p⟩ := (WeaklyConnectedComponent.eq x y).mp ((hW₁ i).elim _ _)
    exact symmPath_idx_eq ((symmMapEquiv eD).mapPath (symmLiftDisjoint i p))
  have hConst₂ (j : Fin n₂) (x y : G₂ j) :
      (eD.objEquiv.symm ⟨j, x⟩).idx = (eD.objEquiv.symm ⟨j, y⟩).idx := by
    obtain ⟨p⟩ := (WeaklyConnectedComponent.eq x y).mp ((hW₂ j).elim _ _)
    exact symmPath_idx_eq ((symmMapEquiv eD.symm).mapPath (symmLiftDisjoint j p))
  let toIdx (i : Fin n₁) : Fin n₂ := (eD.objEquiv ⟨i, (hNE₁ i).some⟩).idx
  let invIdx (j : Fin n₂) : Fin n₁ := (eD.objEquiv.symm ⟨j, (hNE₂ j).some⟩).idx
  have hFwd (i : Fin n₁) (u : G₁ i) : (eD.objEquiv ⟨i, u⟩).idx = toIdx i :=
    hConst₁ i u (hNE₁ i).some
  have hBwd (j : Fin n₂) (w : G₂ j) : (eD.objEquiv.symm ⟨j, w⟩).idx = invIdx j :=
    hConst₂ j w (hNE₂ j).some
  have hleftIdx (i : Fin n₁) : invIdx (toIdx i) = i := by
    let b := eD.objEquiv ⟨i, (hNE₁ i).some⟩
    calc invIdx (toIdx i) = invIdx b.idx := rfl
      _ = (eD.objEquiv.symm b).idx := (hBwd b.idx b.val).symm
      _ = i := by rw [eD.objEquiv.symm_apply_apply]
  have hrightIdx (j : Fin n₂) : toIdx (invIdx j) = j := by
    let a := eD.objEquiv.symm ⟨j, (hNE₂ j).some⟩
    calc toIdx (invIdx j) = toIdx a.idx := rfl
      _ = (eD.objEquiv a).idx := (hFwd a.idx a.val).symm
      _ = j := by rw [eD.objEquiv.apply_symm_apply]
  let eIdx : Fin n₁ ≃ Fin n₂ := ⟨toIdx, invIdx, hleftIdx, hrightIdx⟩
  have hBwd' (i : Fin n₁) (w : G₂ (eIdx i)) : (eD.objEquiv.symm ⟨eIdx i, w⟩).idx = i :=
    (hBwd (eIdx i) w).trans (hleftIdx i)
  have compLeftAux : ∀ {i : Fin n₁} {u : G₁ i} (a : DisjointUnionQuiver G₁)
      (h₁ : a.idx = i) (_ : a = ⟨i, u⟩),
      cast (congrArg G₁ h₁) a.val = u := by
    rintro i u a h₁ rfl; rfl
  have compRightAux : ∀ {i : Fin n₁} {w : G₂ (eIdx i)} (b : DisjointUnionQuiver G₂)
      (h₁ : b.idx = eIdx i) (_ : b = ⟨eIdx i, w⟩),
      cast (congrArg G₂ h₁) b.val = w := by
    rintro i w b h₁ rfl; rfl
  let compObj (i : Fin n₁) : G₁ i ≃ G₂ (eIdx i) :=
    { toFun := fun u ↦ cast (congrArg G₂ (hFwd i u)) (eD.objEquiv ⟨i, u⟩).val
      invFun := fun w ↦ cast (congrArg G₁ (hBwd' i w)) (eD.objEquiv.symm ⟨eIdx i, w⟩).val
      left_inv := fun u ↦ by
        have hEq : eD.objEquiv.symm ⟨eIdx i,
            cast (congrArg G₂ (hFwd i u)) (eD.objEquiv ⟨i, u⟩).val⟩ = ⟨i, u⟩ := by
          have hpair : ∀ (b : DisjointUnionQuiver G₂) {j : Fin n₂} (hj : b.idx = j),
              (⟨j, cast (congrArg G₂ hj) b.val⟩ : DisjointUnionQuiver G₂) = b := by
            rintro ⟨j', v⟩ j rfl; rfl
          change eD.objEquiv.symm ⟨toIdx i,
            cast (congrArg G₂ (hFwd i u)) (eD.objEquiv ⟨i, u⟩).val⟩ = ⟨i, u⟩
          rw [hpair (eD.objEquiv ⟨i, u⟩) (hFwd i u)]
          exact eD.objEquiv.symm_apply_apply ⟨i, u⟩
        exact compLeftAux _ (hBwd' i _) hEq
      right_inv := fun w ↦ by
        have hEq : eD.objEquiv ⟨i,
            cast (congrArg G₁ (hBwd' i w)) (eD.objEquiv.symm ⟨eIdx i, w⟩).val⟩ =
            ⟨eIdx i, w⟩ := by
          have hpair : ∀ (a : DisjointUnionQuiver G₁) {i' : Fin n₁} (hi : a.idx = i'),
              (⟨i', cast (congrArg G₁ hi) a.val⟩ : DisjointUnionQuiver G₁) = a := by
            rintro ⟨i₀, u₀⟩ i' rfl; rfl
          rw [hpair (eD.objEquiv.symm ⟨eIdx i, w⟩) (hBwd' i w)]
          exact eD.objEquiv.apply_symm_apply ⟨eIdx i, w⟩
        exact compRightAux _ (hFwd i _) hEq }
  let compEqObj (i : Fin n₁) (u : G₁ i) :
      eD.objEquiv ⟨i, u⟩ = ⟨eIdx i, (compObj i) u⟩ := by
    have hpair : ∀ (b : DisjointUnionQuiver G₂) {j : Fin n₂} (hj : b.idx = j),
        b = ⟨j, cast (congrArg G₂ hj) b.val⟩ := by
      rintro ⟨j', v⟩ j rfl; rfl
    exact hpair (eD.objEquiv ⟨i, u⟩) (hFwd i u)
  let compHom (i : Fin n₁) (u₁ u₂ : G₁ i) : (u₁ ⟶ u₂) ≃ (compObj i u₁ ⟶ compObj i u₂) :=
    ((DisjointUnionQuiver.homDiagEquiv G₁ i u₁ u₂).symm.trans
      (eD.homEquiv (a := ⟨i, u₁⟩) (b := ⟨i, u₂⟩))).trans
      ((homCongr (compEqObj i u₁) (compEqObj i u₂)).trans
        (DisjointUnionQuiver.homDiagEquiv G₂ (eIdx i) (compObj i u₁) (compObj i u₂)))
  exact ⟨eIdx, fun i ↦ ⟨compObj i, fun {u₁ u₂} ↦ compHom i u₁ u₂⟩, compEqObj⟩

private noncomputable def graphMonoidMapOfEquiv {A : Type u₁} {B : Type u₂}
    [Quiver.{v₁} A] [Quiver.{v₂} B] (e : Quiver.Equiv A B) :
    GraphMonoid A →+ GraphMonoid B :=
  GraphMonoid.lift (fun a ↦ GraphMonoid.of (e.objEquiv a)) fun u hu ↦ by
    have hfinU : Finite (Star u) := hu.2
    have hneU : Nonempty (Star u) := hu.1
    let eqStar : Star u ≃ Star (e.objEquiv u) :=
      _root_.Equiv.ofBijective (e.toPrefunctor.star u) (e.star_bijective u)
    have hu' : IsRegularVertex (e.objEquiv u) :=
      ⟨⟨eqStar hneU.some⟩, Finite.of_equiv _ eqStar⟩
    rw [GraphMonoid.of_eq_sum_star hu']
    exact (finsum_comp_equiv eqStar (f := fun s ↦ GraphMonoid.of s.1)).symm

private noncomputable def graphMonoidProjDisjointUnion {n : ℕ}
    (G : Fin n → Type u) [∀ i, Quiver.{v} (G i)] (i₀ : Fin n) :
    GraphMonoid (DisjointUnionQuiver G) →+ GraphMonoid (G i₀) :=
  GraphMonoid.lift
    (fun a ↦ if h : a.idx = i₀ then GraphMonoid.of (h ▸ a.val) else 0) fun a ha ↦ by
      classical
      have _ : Finite (Star a) := ha.2
      by_cases hi : a.idx = i₀
      · subst hi
        have hu : IsRegularVertex a.val :=
          ⟨⟨DisjointUnionQuiver.starEquiv a ha.1.some⟩,
            Finite.of_equiv _ (DisjointUnionQuiver.starEquiv a)⟩
        have hL : (if h : a.idx = a.idx then GraphMonoid.of (h ▸ a.val) else 0) =
            GraphMonoid.of a.val := dite_eq_left rfl
        rw [hL, GraphMonoid.of_eq_sum_star hu]
        have hstep : ∀ s : Star a,
            (if h : s.1.idx = a.idx then GraphMonoid.of (h ▸ s.1.val) else 0) =
              GraphMonoid.of (DisjointUnionQuiver.starEquiv a s).1 := fun s ↦ by
          rcases s with ⟨⟨j, y⟩, ⟨hj, e⟩⟩
          dsimp at hj
          have hj' : j = a.idx := hj.symm
          subst hj'
          rw [dite_eq_left (rfl : a.idx = a.idx), DisjointUnionQuiver.starEquiv_apply_fst]
        rw [finsum_congr hstep]
        exact (finsum_comp_equiv (DisjointUnionQuiver.starEquiv a)
          (f := fun t ↦ GraphMonoid.of t.1)).symm
      · have hL : (if h : a.idx = i₀ then GraphMonoid.of (h ▸ a.val) else 0) = 0 :=
          dite_eq_right fun h ↦ absurd h hi
        rw [hL]
        have hstep : ∀ s : Star a,
            (if h : s.1.idx = i₀ then GraphMonoid.of (h ▸ s.1.val) else 0) = 0 := fun s ↦
          dite_eq_right fun hs ↦ absurd (s.2.1.trans hs) hi
        rw [finsum_congr hstep, finsum_zero]

private lemma graphMonoidProjDisjointUnion_of {n : ℕ}
    {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)] (i₀ i : Fin n) (u : G i) :
    graphMonoidProjDisjointUnion G i₀ (GraphMonoid.of ⟨i, u⟩) =
      if h : i = i₀ then GraphMonoid.of (h ▸ u) else 0 := by
  rw [graphMonoidProjDisjointUnion, GraphMonoid.lift_of]

private noncomputable def childrenFinset {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {R : V} (k : UnfoldingVertex R) :
    Finset (UnfoldingVertex R) := by
  classical
  let _ : Fintype (Star k.target) := Fintype.ofFinite _
  exact Finset.univ.image fun s : Star k.target ↦ ⟨s.1, k.path.cons s.2⟩

private lemma mem_childrenFinset {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {R : V} {k p : UnfoldingVertex R} :
    p ∈ childrenFinset k ↔ Nonempty (k ⟶ p) := by
  classical
  simp only [childrenFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨tar, arr⟩, rfl⟩; exact ⟨ULift.up ⟨arr, rfl⟩⟩
  · rintro ⟨⟨arr, hp⟩⟩
    exact ⟨⟨p.target, arr⟩, UnfoldingVertex.ext rfl (heq_of_eq hp.symm)⟩

private lemma childrenFinset_injOn {V : Type u} [Quiver.{v} V] {R : V} (k : UnfoldingVertex R) :
    Function.Injective (fun s : Star k.target ↦ (⟨s.1, k.path.cons s.2⟩ : UnfoldingVertex R)) := by
  rintro ⟨t₁, e₁⟩ ⟨t₂, e₂⟩ h
  have ht : t₁ = t₂ := congrArg UnfoldingVertex.target h
  subst ht
  have hp : k.path.cons e₁ = k.path.cons e₂ :=
    eq_of_heq ((UnfoldingVertex.mk.injEq _ _ _ _).mp h).2
  cases hp; rfl

private lemma sum_childrenFinset_eq_finsum {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {R : V} {M : Type w} [AddCommMonoid M]
    (k : UnfoldingVertex R) (f : V → M) :
    ∑ p ∈ childrenFinset k, f p.target = ∑ᶠ s : Star k.target, f s.1 := by
  classical
  let _ : Fintype (Star k.target) := Fintype.ofFinite _
  rw [childrenFinset, Finset.sum_image (fun s _ t _ h ↦ childrenFinset_injOn _ h)]
  exact (finsum_eq_sum_of_fintype fun s : Star k.target ↦ f s.1).symm

private noncomputable def frontierFinset {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {R : V} (K : Finset (UnfoldingVertex R)) :
    Finset (UnfoldingVertex R) := by
  classical
  exact (K.biUnion childrenFinset).filter (· ∉ K)

private lemma mem_frontierFinset {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {R : V} {K : Finset (UnfoldingVertex R)} {p : UnfoldingVertex R} :
    p ∈ frontierFinset K ↔ p ∉ K ∧ ∃ k ∈ K, Nonempty (k ⟶ p) := by
  classical
  simp only [frontierFinset, Finset.mem_filter, Finset.mem_biUnion, mem_childrenFinset]
  exact ⟨fun ⟨⟨k, hk, he⟩, hp⟩ ↦ ⟨hp, k, hk, he⟩, fun ⟨hp, k, hk, he⟩ ↦ ⟨⟨k, hk, he⟩, hp⟩⟩

private lemma unfolding_parent_unique {V : Type u} [Quiver.{v} V] {R : V}
    {k₁ k₂ p : UnfoldingVertex R} (e₁ : k₁ ⟶ p) (e₂ : k₂ ⟶ p) : k₁ = k₂ := by
  have heq : k₁.path.cons e₁.down.arrow = k₂.path.cons e₂.down.arrow :=
    e₁.down.eq_cons.symm.trans e₂.down.eq_cons
  have hk_tar : k₁.target = k₂.target := Path.obj_eq_of_cons_eq_cons heq
  have hk_p : k₁.path ≍ k₂.path := Path.heq_of_cons_eq_cons heq
  exact UnfoldingVertex.ext hk_tar hk_p

private noncomputable def multiTargetGM {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) :
    MultiSpiderGraph G ρ → GraphMonoid (DisjointUnionQuiver G)
  | .root => ∑ i : Fin n, ∑ j : Fin (m i), GraphMonoid.of ⟨i, ρ i j⟩
  | .comp i u => GraphMonoid.of ⟨i, u⟩

private lemma multiTargetGM_eq_sum_star {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    [∀ i, Finite (G i)] [∀ i (a b : G i), Finite (a ⟶ b)] (hNS : ∀ i, HasNoSinks (G i))
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) (x : MultiSpiderGraph G ρ) :
    multiTargetGM ρ x = ∑ᶠ s : Star x, multiTargetGM ρ s.1 := by
  classical
  have hfinDU : ∀ a : DisjointUnionQuiver G, Finite (Star a) := fun a ↦ inferInstance
  cases x with
  | root =>
    let _ : Fintype (Star (MultiSpiderGraph.root : MultiSpiderGraph G ρ)) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype,
      ← _root_.Equiv.sum_comp (MultiSpiderGraph.rootStarEquiv ρ) fun s ↦ multiTargetGM ρ s.1,
      Fintype.sum_sigma]
    rfl
  | comp i u =>
    have hfinU : Finite (Star u) := inferInstance
    have hfinDU_iu : Finite (Star (⟨i, u⟩ : DisjointUnionQuiver G)) := hfinDU ⟨i, u⟩
    have hreg : IsRegularVertex (⟨i, u⟩ : DisjointUnionQuiver G) :=
      ⟨⟨(DisjointUnionQuiver.starEquiv ⟨i, u⟩).symm
        ((hasNoSinks_iff_nonempty_star (G i)).mp (hNS i) u).some⟩, hfinDU_iu⟩
    rw [multiTargetGM, GraphMonoid.of_eq_sum_star hreg]
    let eComp : Star (MultiSpiderGraph.comp i u : MultiSpiderGraph G ρ) ≃
        Star (⟨i, u⟩ : DisjointUnionQuiver G) :=
      { toFun := fun
          | ⟨.root, emp⟩ => PEmpty.elim emp
          | ⟨.comp j w, ⟨h, e⟩⟩ => ⟨⟨j, w⟩, ⟨h, e⟩⟩
        invFun := fun ⟨⟨j, w⟩, ⟨h, e⟩⟩ ↦ ⟨.comp j w, ⟨h, e⟩⟩
        left_inv := fun
          | ⟨.root, emp⟩ => PEmpty.elim emp
          | ⟨.comp _ _, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    have hst : ∀ s : Star (MultiSpiderGraph.comp i u : MultiSpiderGraph G ρ),
        multiTargetGM ρ s.1 = GraphMonoid.of (eComp s).1 := by
      rintro ⟨_ | ⟨j, w⟩, e⟩
      · exact PEmpty.elim e
      · rcases e with ⟨_, _⟩; rfl
    rw [finsum_congr hst]
    exact (finsum_comp_equiv eComp (f := fun t ↦ GraphMonoid.of t.1)).symm

private lemma frontier_multiTargetGM_sum_aux {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    [∀ i, Finite (G i)] [∀ i (a b : G i), Finite (a ⟶ b)] (hNS : ∀ i, HasNoSinks (G i))
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i) :
    ∀ (s : ℕ) (K : Finset (UnfoldingVertex (MultiSpiderGraph.root : MultiSpiderGraph G ρ))),
      IsPrefixClosed K → unfoldingRoot (MultiSpiderGraph.root : MultiSpiderGraph G ρ) ∈ K →
      (let _ := Classical.decEq (UnfoldingVertex (MultiSpiderGraph.root : MultiSpiderGraph G ρ));
        (K.erase (unfoldingRoot (MultiSpiderGraph.root : MultiSpiderGraph G ρ))).card = s) →
      ∑ p ∈ frontierFinset K, multiTargetGM ρ p.target =
        ∑ i : Fin n, ∑ j : Fin (m i), GraphMonoid.of ⟨i, ρ i j⟩
  | 0, K, _, hroot, hcard => by
    classical
    let rt : UnfoldingVertex (MultiSpiderGraph.root : MultiSpiderGraph G ρ) :=
      unfoldingRoot (MultiSpiderGraph.root : MultiSpiderGraph G ρ)
    have hKe : K.erase rt = ∅ := Finset.card_eq_zero.mp hcard
    have hKeq : K = {rt} := by
      ext p; constructor
      · intro hp; by_contra hp0
        have hpne : p ≠ rt := fun h ↦ hp0 (Finset.mem_singleton.mpr h)
        exact Finset.notMem_empty p (hKe ▸ Finset.mem_erase.mpr ⟨hpne, hp⟩)
      · intro hp; rw [Finset.mem_singleton] at hp; exact hp ▸ hroot
    subst hKeq
    have hfr : frontierFinset ({rt} :
        Finset (UnfoldingVertex (MultiSpiderGraph.root : MultiSpiderGraph G ρ))) =
        childrenFinset rt := by
      ext p; simp only [mem_frontierFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨_, k, rfl, hk⟩; exact mem_childrenFinset.mpr hk
      · intro hp
        obtain ⟨hk⟩ := mem_childrenFinset.mp hp
        refine ⟨fun h0 ↦ ?_, _, rfl, ⟨hk⟩⟩
        have hlen := congrArg (fun z : UnfoldingVertex _ ↦ z.path.length) h0
        have heq := congrArg Path.length hk.down.eq_cons
        rw [heq, Path.length_cons] at hlen
        have hrt0 : rt.path.length = 0 := rfl
        omega
    rw [hfr, sum_childrenFinset_eq_finsum, ← multiTargetGM_eq_sum_star hNS ρ rt.target]; rfl
  | s + 1, K, hpc, hroot, hcard => by
    classical
    let rt : UnfoldingVertex (MultiSpiderGraph.root : MultiSpiderGraph G ρ) :=
      unfoldingRoot (MultiSpiderGraph.root : MultiSpiderGraph G ρ)
    have hcard_pos : 0 < (K.erase rt).card := by rw [hcard]; exact Nat.succ_pos s
    have hne : (K.erase rt).Nonempty := Finset.card_pos.mp hcard_pos
    obtain ⟨k₀, hk₀_er, hk₀_max⟩ := Finset.exists_max_image (K.erase rt) (fun p ↦ p.path.length) hne
    have hk₀_ne : k₀ ≠ rt := (Finset.mem_erase.mp hk₀_er).1
    have hk₀_mem : k₀ ∈ K := (Finset.mem_erase.mp hk₀_er).2
    have hmax_all : ∀ k ∈ K, k.path.length ≤ k₀.path.length := fun k hk ↦ by
      by_cases hkr : k = rt
      · subst hkr; simp [rt]
      · exact hk₀_max k (Finset.mem_erase.mpr ⟨hkr, hk⟩)
    let K' := K.erase k₀
    have hpc' : IsPrefixClosed K' := fun {a b} ⟨e⟩ hb ↦ by
      have haK := hpc ⟨e⟩ (Finset.mem_erase.mp hb).2
      refine Finset.mem_erase.mpr ⟨fun ha0 ↦ ?_, haK⟩
      have hlen : b.path.length = a.path.length + 1 := by rw [e.down.eq_cons, Path.length_cons]
      have hle := hmax_all b (Finset.mem_erase.mp hb).2
      rw [ha0] at hlen; exact Nat.not_succ_le_self _ (hlen ▸ hle)
    have hroot' : rt ∈ K' := Finset.mem_erase.mpr ⟨hk₀_ne.symm, hroot⟩
    have hcard' : (K'.erase rt).card = s := by
      have hmem : k₀ ∈ K.erase rt := hk₀_er
      rw [Finset.erase_right_comm, Finset.card_erase_of_mem hmem, hcard]; rfl
    have ih := frontier_multiTargetGM_sum_aux hNS ρ s K' hpc' hroot' hcard'
    have hsub : childrenFinset k₀ ⊆ frontierFinset K := fun p hp ↦ by
      obtain ⟨e⟩ := mem_childrenFinset.mp hp
      refine mem_frontierFinset.mpr ⟨fun hpK ↦ ?_, k₀, hk₀_mem, ⟨e⟩⟩
      have hlen : p.path.length = k₀.path.length + 1 := by rw [e.down.eq_cons, Path.length_cons]
      have hle := hmax_all p hpK
      omega
    have hk₀_fr' : k₀ ∈ frontierFinset K' := by
      rcases k₀ with ⟨tar, p⟩
      cases p with
      | nil => exact (hk₀_ne rfl).elim
      | cons p₀ arr =>
        let q : UnfoldingVertex (MultiSpiderGraph.root : MultiSpiderGraph G ρ) := ⟨_, p₀⟩
        let eqk : q ⟶ ⟨tar, p₀.cons arr⟩ := ULift.up ⟨arr, rfl⟩
        have hqK : q ∈ K := hpc ⟨eqk⟩ hk₀_mem
        have hqne : q ≠ ⟨tar, p₀.cons arr⟩ := fun h ↦ by
          have hl := congrArg (fun z : UnfoldingVertex _ ↦ z.path.length) h
          have hl' : p₀.length = p₀.length + 1 := hl
          omega
        exact mem_frontierFinset.mpr ⟨Finset.notMem_erase _ _, q, Finset.mem_erase.mpr ⟨hqne, hqK⟩,
          ⟨eqk⟩⟩
    have h_er_eq : (frontierFinset K').erase k₀ = frontierFinset K \ childrenFinset k₀ := by
      ext p; simp only [Finset.mem_erase, Finset.mem_sdiff, mem_frontierFinset, mem_childrenFinset]
      constructor
      · rintro ⟨hpne, hpK', q, hqK', ⟨eqp⟩⟩
        have hpK : p ∉ K := fun hpK ↦ hpK' (Finset.mem_erase.mpr ⟨hpne, hpK⟩)
        refine ⟨⟨hpK, q, (Finset.mem_erase.mp hqK').2, ⟨eqp⟩⟩, fun ⟨ekp⟩ ↦ ?_⟩
        exact (Finset.mem_erase.mp hqK').1 (unfolding_parent_unique eqp ekp)
      · rintro ⟨⟨hpK, q, hqK, ⟨eqp⟩⟩, hnc⟩
        have hpne : p ≠ k₀ := fun h ↦ hpK (h ▸ hk₀_mem)
        have hqne : q ≠ k₀ := fun h ↦ hnc ⟨h ▸ eqp⟩
        exact ⟨hpne, fun h ↦ hpK (Finset.mem_erase.mp h).2, q,
          Finset.mem_erase.mpr ⟨hqne, hqK⟩, ⟨eqp⟩⟩
    have hsum_k₀ : ∑ p ∈ childrenFinset k₀, multiTargetGM ρ p.target =
        multiTargetGM ρ k₀.target := by
      rw [sum_childrenFinset_eq_finsum, ← multiTargetGM_eq_sum_star hNS ρ k₀.target]
    rw [← Finset.sum_sdiff hsub, ← h_er_eq, hsum_k₀, add_comm,
      Finset.add_sum_erase (frontierFinset K') (fun p ↦ multiTargetGM ρ p.target) hk₀_fr']
    exact ih

private lemma frontier_multiTargetGM_sum {n : ℕ} {G : Fin n → Type u} [∀ i, Quiver.{v} (G i)]
    [∀ i, Finite (G i)] [∀ i (a b : G i), Finite (a ⟶ b)] (hNS : ∀ i, HasNoSinks (G i))
    {m : Fin n → ℕ} (ρ : ∀ i : Fin n, Fin (m i) → G i)
    {K : Finset (UnfoldingVertex (MultiSpiderGraph.root : MultiSpiderGraph G ρ))}
    (hpc : IsPrefixClosed K) (hroot : unfoldingRoot .root ∈ K) :
    ∑ p ∈ frontierFinset K, multiTargetGM ρ p.target =
      ∑ i : Fin n, ∑ j : Fin (m i), GraphMonoid.of ⟨i, ρ i j⟩ :=
  frontier_multiTargetGM_sum_aux hNS ρ _ K hpc hroot rfl

private lemma frontier_equiv_compl_sources {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {R : V} {K : Finset (UnfoldingVertex R)}
    (hroot : unfoldingRoot R ∈ K) (p : ComplSubquiver (K : Set (UnfoldingVertex R))) :
    p.val ∈ frontierFinset K ↔ IsEmpty (Costar p) := by
  rw [mem_frontierFinset]
  constructor
  · rintro ⟨_, k, hk, ⟨ek⟩⟩
    refine ⟨fun ⟨a, ea⟩ ↦ a.property (Finset.mem_coe.mpr ((unfolding_parent_unique ea ek) ▸ hk))⟩
  · intro hemp
    have hpne : p.val ≠ unfoldingRoot R := fun h ↦ p.property (Finset.mem_coe.mpr (h ▸ hroot))
    rcases p with ⟨⟨tar, path⟩, hpMem⟩
    cases path with
    | nil => exact (hpne rfl).elim
    | cons p₀ arr =>
      let k : UnfoldingVertex R := ⟨_, p₀⟩
      have hk : k ∈ K := by
        by_contra hnk
        let k' : ComplSubquiver (K : Set (UnfoldingVertex R)) := ⟨k, Finset.mem_coe.not.mpr hnk⟩
        let ek : k' ⟶ ⟨⟨tar, p₀.cons arr⟩, hpMem⟩ := ULift.up ⟨arr, rfl⟩
        exact hemp.false ⟨k', ek⟩
      exact ⟨Finset.mem_coe.not.mp hpMem, k, hk, ⟨ULift.up ⟨arr, rfl⟩⟩⟩

end ClassificationHelpers

/-! ### 2. Classification of Almost Isomorphic Spider Unfolding Trees -/

section SpiderClassificationTheorem

/-- **Multi-spider almost-isomorphism classification theorem**: two rooted multi-component spider
products `MultiSpiderGraph G₁ ρ₁` and `MultiSpiderGraph G₂ ρ₂` whose components `G₁ i` and `G₂ j`
are nonempty, finite, source-free, sink-free, and weakly connected with
`IsNonRedundant (DisjointUnionQuiver G₁)` and `IsNonRedundant (DisjointUnionQuiver G₂)` have almost
isomorphic unfolding trees if and only if there exist a component index equivalence
`eIdx : Fin n₁ ≃ Fin n₂` and quiver isomorphisms `eComp i : Quiver.Equiv (G₁ i) (G₂ (eIdx i))`
matching attaching sums in `Quiver.GraphMonoid (G₂ (eIdx i))`. -/
theorem almostIsomorphicUnfoldingTrees_multiSpider_iff
    {n₁ n₂ : ℕ} {G₁ : Fin n₁ → Type u₁} {G₂ : Fin n₂ → Type u₂}
    [∀ i, Quiver.{v₁} (G₁ i)] [∀ j, Quiver.{v₂} (G₂ j)]
    [∀ i, Finite (G₁ i)] [∀ j, Finite (G₂ j)]
    [∀ i (a b : G₁ i), Finite (a ⟶ b)] [∀ j (a b : G₂ j), Finite (a ⟶ b)]
    {m₁ : Fin n₁ → ℕ} {m₂ : Fin n₂ → ℕ}
    (ρ₁ : ∀ i : Fin n₁, Fin (m₁ i) → G₁ i) (ρ₂ : ∀ j : Fin n₂, Fin (m₂ j) → G₂ j)
    (hNE₁ : ∀ i, Nonempty (G₁ i)) (hNE₂ : ∀ j, Nonempty (G₂ j))
    (hSrc₁ : ∀ i, IsSourceFree (G₁ i)) (hSrc₂ : ∀ j, IsSourceFree (G₂ j))
    (hNS₁ : ∀ i, HasNoSinks (G₁ i)) (hNS₂ : ∀ j, HasNoSinks (G₂ j))
    (hW₁ : ∀ i, Subsingleton (WeaklyConnectedComponent (G₁ i)))
    (hW₂ : ∀ j, Subsingleton (WeaklyConnectedComponent (G₂ j)))
    (hNR₁ : IsNonRedundant (DisjointUnionQuiver G₁))
    (hNR₂ : IsNonRedundant (DisjointUnionQuiver G₂))
    (hRoot₁ : RootedConnected (MultiSpiderGraph.root : MultiSpiderGraph G₁ ρ₁))
    (hRoot₂ : RootedConnected (MultiSpiderGraph.root : MultiSpiderGraph G₂ ρ₂)) :
    AlmostIsomorphicUnfoldingTrees
        (MultiSpiderGraph.root : MultiSpiderGraph G₁ ρ₁)
        (MultiSpiderGraph.root : MultiSpiderGraph G₂ ρ₂) ↔
      ∃ (eIdx : Fin n₁ ≃ Fin n₂) (eComp : ∀ i : Fin n₁, Quiver.Equiv (G₁ i) (G₂ (eIdx i))),
        ∀ i : Fin n₁,
          ∑ j : Fin (m₁ i), GraphMonoid.of ((eComp i).objEquiv (ρ₁ i j)) =
            ∑ k : Fin (m₂ (eIdx i)), GraphMonoid.of (ρ₂ (eIdx i) k) := by
  classical
  constructor
  · rintro ⟨K₁, K₂, hK₁, hK₂, ⟨φ⟩⟩
    obtain ⟨N₀₁, hN₀₁⟩ := prefixClosed_length_bound K₁
    obtain ⟨N₀₂, hN₀₂⟩ := prefixClosed_length_bound K₂
    let U₁ := UnfoldingVertex (MultiSpiderGraph.root : MultiSpiderGraph G₁ ρ₁)
    let U₂ := UnfoldingVertex (MultiSpiderGraph.root : MultiSpiderGraph G₂ ρ₂)
    let rt₁ : U₁ := unfoldingRoot (MultiSpiderGraph.root : MultiSpiderGraph G₁ ρ₁)
    let rt₂ : U₂ := unfoldingRoot (MultiSpiderGraph.root : MultiSpiderGraph G₂ ρ₂)
    let N₁ : ℕ :=
      if h : rt₂ ∈ K₂ then max N₀₁ 1
      else max (max N₀₁ 1)
        ((φ.objEquiv.symm ⟨rt₂, Finset.mem_coe.not.mpr h⟩).val.path.length + 1)
    let N₂ : ℕ :=
      if h : rt₁ ∈ K₁ then max N₀₂ 1
      else max (max N₀₂ 1)
        ((φ.objEquiv ⟨rt₁, Finset.mem_coe.not.mpr h⟩).val.path.length + 1)
    have hForw : ∀ a : DisjointUnionQuiver G₁, ∃ b : DisjointUnionQuiver G₂,
        Nonempty (RootedEquiv (UnfoldingVertex a) (unfoldingRoot a)
          (UnfoldingVertex b) (unfoldingRoot b)) := fun a ↦ by
      obtain ⟨p, hp_len, hp_tar⟩ := multiSpider_exists_unfolding_ge ρ₁ hRoot₁ hSrc₁ N₁ a
      have hp_nk : p ∉ (K₁ : Set U₁) := fun hp ↦ by
        have hlt := hN₀₁ p (Finset.mem_coe.mp hp)
        have hle : N₀₁ ≤ N₁ := by dsimp [N₁]; split <;> omega
        omega
      let p' : ComplSubquiver (K₁ : Set U₁) := ⟨p, hp_nk⟩
      have hq_nr : (φ.objEquiv p').val ≠ rt₂ := fun h0 ↦ by
        by_cases h2 : rt₂ ∈ K₂
        · exact (φ.objEquiv p').property (Finset.mem_coe.mpr (h0 ▸ h2))
        · have heq : φ.objEquiv p' = ⟨rt₂, Finset.mem_coe.not.mpr h2⟩ := Subtype.ext h0
          have heq' : p' = φ.objEquiv.symm ⟨rt₂, Finset.mem_coe.not.mpr h2⟩ :=
            φ.objEquiv.eq_symm_apply.mpr heq
          have hlt : N₁ ≤ p'.val.path.length := hp_len
          have hlen_eq : p'.val.path.length =
              (φ.objEquiv.symm ⟨rt₂, Finset.mem_coe.not.mpr h2⟩).val.path.length :=
            congrArg (fun z : ComplSubquiver (K₁ : Set U₁) ↦ z.val.path.length) heq'
          rw [hlen_eq] at hlt
          dsimp [N₁] at hlt; rw [dite_eq_right fun h ↦ absurd h h2] at hlt; omega
      have htar_ne := multiSpider_target_ne_root hq_nr
      let b := multiSpiderNonRootToDU (φ.objEquiv p').val.target htar_ne
      have ep := (path_of_complSubquiver_equiv_reach hK₁ hK₂ φ p').some
      have e1 := (unfoldingEquivNonRootToDU p.target
        (by rw [hp_tar]; exact fun h ↦ by cases h)).symm
      have e2 := unfoldingEquivNonRootToDU (φ.objEquiv p').val.target htar_ne
      have hca : multiSpiderNonRootToDU p.target
          (by rw [hp_tar]; exact fun h ↦ by cases h) = a := by
        rcases p with ⟨tar, path⟩
        dsimp only at hp_tar
        subst hp_tar
        rfl
      exact ⟨b, ⟨((unfoldingRootCast hca).symm.trans e1).trans (ep.trans e2)⟩⟩
    have hBack : ∀ b : DisjointUnionQuiver G₂, ∃ a : DisjointUnionQuiver G₁,
        Nonempty (RootedEquiv (UnfoldingVertex a) (unfoldingRoot a)
          (UnfoldingVertex b) (unfoldingRoot b)) := fun b ↦ by
      obtain ⟨q, hq_len, hq_tar⟩ := multiSpider_exists_unfolding_ge ρ₂ hRoot₂ hSrc₂ N₂ b
      have hq_nk : q ∉ (K₂ : Set U₂) := fun hq ↦ by
        have hlt := hN₀₂ q (Finset.mem_coe.mp hq)
        have hle : N₀₂ ≤ N₂ := by dsimp [N₂]; split <;> omega
        omega
      let q' : ComplSubquiver (K₂ : Set U₂) := ⟨q, hq_nk⟩
      have hp_nr : (φ.objEquiv.symm q').val ≠ rt₁ := fun h0 ↦ by
        by_cases h1 : rt₁ ∈ K₁
        · exact (φ.objEquiv.symm q').property (Finset.mem_coe.mpr (h0 ▸ h1))
        · have heq : φ.objEquiv.symm q' = ⟨rt₁, Finset.mem_coe.not.mpr h1⟩ := Subtype.ext h0
          have heq' : q' = φ.objEquiv ⟨rt₁, Finset.mem_coe.not.mpr h1⟩ :=
            φ.objEquiv.symm_apply_eq.mp heq
          have hlt : N₂ ≤ q'.val.path.length := hq_len
          have hlen_eq : q'.val.path.length =
              (φ.objEquiv ⟨rt₁, Finset.mem_coe.not.mpr h1⟩).val.path.length :=
            congrArg (fun z : ComplSubquiver (K₂ : Set U₂) ↦ z.val.path.length) heq'
          rw [hlen_eq] at hlt
          dsimp [N₂] at hlt; rw [dite_eq_right fun h ↦ absurd h h1] at hlt; omega
      have htar_ne := multiSpider_target_ne_root hp_nr
      let a := multiSpiderNonRootToDU (φ.objEquiv.symm q').val.target htar_ne
      have eq' := (path_of_complSubquiver_equiv_reach hK₂ hK₁ φ.symm q').some
      have e1 := unfoldingEquivNonRootToDU q.target
        (by rw [hq_tar]; exact fun h ↦ by cases h)
      have e2 := unfoldingEquivNonRootToDU (φ.objEquiv.symm q').val.target htar_ne
      have hcb : multiSpiderNonRootToDU q.target
          (by rw [hq_tar]; exact fun h ↦ by cases h) = b := by
        rcases q with ⟨tar, path⟩
        dsimp only at hq_tar
        subst hq_tar
        rfl
      exact ⟨a, ⟨(e2.symm.trans eq'.symm).trans (e1.trans (unfoldingRootCast hcb))⟩⟩
    let eD := equivOfNonRedundantUnfoldingMatch hNR₁ hNR₂ hForw hBack
    obtain ⟨eIdx, eComp, hCompEq⟩ := splitDisjointUnionEquiv hNE₁ hNE₂ hW₁ hW₂ eD
    let _ : Fintype (MultiSpiderGraph G₁ ρ₁) := Fintype.ofFinite _
    let _ : ∀ x y : MultiSpiderGraph G₁ ρ₁, Fintype (x ⟶ y) := fun x y ↦ Fintype.ofFinite _
    let _ : Fintype (MultiSpiderGraph G₂ ρ₂) := Fintype.ofFinite _
    let _ : ∀ x y : MultiSpiderGraph G₂ ρ₂, Fintype (x ⟶ y) := fun x y ↦ Fintype.ofFinite _
    let B₁ : Finset U₁ :=
      (finite_unfoldingVertex_length_lt
        (MultiSpiderGraph.root : MultiSpiderGraph G₁ ρ₁) N₁).toFinset
    have hB₁_mem (p) : p ∈ B₁ ↔ p.path.length < N₁ := Set.Finite.mem_toFinset _
    let K₁' : Finset U₁ := K₁ ∪ B₁
    have hK₁'_pc : IsPrefixClosed K₁' := by
      refine isPrefixClosed_union hK₁ fun a b ⟨e⟩ hb ↦ ?_
      rw [hB₁_mem] at hb ⊢
      have hlen : b.path.length = a.path.length + 1 := by rw [e.down.eq_cons, Path.length_cons]
      omega
    have hroot₁' : rt₁ ∈ K₁' :=
      Finset.mem_union_right _ ((hB₁_mem _).mpr (by dsimp [N₁, rt₁]; split <;> omega))
    let S₁ : Finset (ComplSubquiver (K₁ : Set U₁)) :=
      B₁.subtype fun p ↦ p ∉ (K₁ : Set U₁)
    let S₂ : Finset (ComplSubquiver (K₂ : Set U₂)) := S₁.image φ.objEquiv
    let K₂' : Finset U₂ := K₂ ∪ S₂.image Subtype.val
    have hS₁_mem (p : ComplSubquiver (K₁ : Set U₁)) : p ∈ S₁ ↔ p.val ∈ K₁' := by
      simp only [S₁, Finset.mem_subtype, K₁', Finset.mem_union]
      exact ⟨Or.inr, fun | Or.inl h => (p.property (Finset.mem_coe.mpr h)).elim | Or.inr h => h⟩
    have hK₂'_mem (q : U₂) (hq : q ∉ (K₂ : Set U₂)) :
        q ∈ K₂' ↔ (φ.objEquiv.symm ⟨q, hq⟩) ∈ S₁ := by
      simp only [K₂', Finset.mem_union, Finset.mem_image, S₂]
      constructor
      · rintro (hq2 | ⟨q', ⟨p', hp', hqp⟩, hqval⟩)
        · exact (hq (Finset.mem_coe.mpr hq2)).elim
        · have heq : (⟨q, hq⟩ : ComplSubquiver (K₂ : Set U₂)) = φ.objEquiv p' :=
            Subtype.ext (hqval.symm.trans (congrArg Subtype.val hqp.symm))
          have hp'_eq : p' = φ.objEquiv.symm ⟨q, hq⟩ := φ.objEquiv.eq_symm_apply.mpr heq.symm
          rwa [← hp'_eq]
      · intro hp
        exact Or.inr ⟨φ.objEquiv (φ.objEquiv.symm ⟨q, hq⟩), ⟨_, hp, rfl⟩,
          congrArg Subtype.val (φ.objEquiv.apply_symm_apply _)⟩
    have hK₂'_pc : IsPrefixClosed K₂' := fun {u w} ⟨f⟩ hw ↦ by
      by_cases hu : u ∈ K₂
      · exact Finset.mem_union_left _ hu
      · by_cases hw2 : w ∈ K₂
        · exact (hu (hK₂ ⟨f⟩ hw2)).elim
        · have hf : (⟨u, hu⟩ : ComplSubquiver (K₂ : Set U₂)) ⟶ ⟨w, hw2⟩ := f
          have hp_arr : φ.objEquiv.symm ⟨u, hu⟩ ⟶ φ.objEquiv.symm ⟨w, hw2⟩ :=
            φ.homEquiv.symm (homOfEq hf
              (φ.objEquiv.apply_symm_apply _).symm (φ.objEquiv.apply_symm_apply _).symm)
          exact (hK₂'_mem u hu).mpr ((hS₁_mem _).mpr
            (hK₁'_pc ⟨hp_arr⟩ ((hS₁_mem _).mp ((hK₂'_mem w hw2).mp hw))))
    have hroot₂' : rt₂ ∈ K₂' := by
      by_cases hr2 : rt₂ ∈ K₂
      · exact Finset.mem_union_left _ hr2
      · refine (hK₂'_mem _ (Finset.mem_coe.not.mpr hr2)).mpr ((hS₁_mem _).mpr ?_)
        refine Finset.mem_union_right _ ((hB₁_mem _).mpr ?_)
        dsimp [N₁]; rw [dite_eq_right fun h ↦ absurd h hr2]; omega
    let φ' : Quiver.Equiv (ComplSubquiver (K₁' : Set U₁)) (ComplSubquiver (K₂' : Set U₂)) :=
      { objEquiv :=
          { toFun := fun p ↦
              have hp1 : p.val ∉ (K₁ : Set U₁) := fun h ↦
                p.property (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
              let q := φ.objEquiv ⟨p.val, hp1⟩
              ⟨q.val, fun hq2' ↦ by
                have hq_eq : φ.objEquiv.symm ⟨q.val, q.property⟩ = ⟨p.val, hp1⟩ :=
                  φ.objEquiv.symm_apply_apply _
                have hpS : (⟨p.val, hp1⟩ : ComplSubquiver (K₁ : Set U₁)) ∈ S₁ :=
                  hq_eq ▸ (hK₂'_mem q.val q.property).mp (Finset.mem_coe.mp hq2')
                exact p.property (Finset.mem_coe.mpr ((hS₁_mem _).mp hpS))⟩
            invFun := fun q ↦
              have hq2 : q.val ∉ (K₂ : Set U₂) := fun h ↦
                q.property (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
              let p := φ.objEquiv.symm ⟨q.val, hq2⟩
              ⟨p.val, fun hp1' ↦ q.property (Finset.mem_coe.mpr ((hK₂'_mem q.val hq2).mpr
                ((hS₁_mem p).mpr hp1')))⟩
            left_inv := fun p ↦ Subtype.ext <| by
              dsimp
              have h : φ.objEquiv.symm ⟨(φ.objEquiv ⟨p.val, _⟩).val, _⟩ =
                  φ.objEquiv.symm (φ.objEquiv ⟨p.val, fun h ↦ p.property (Finset.mem_coe.mpr
                    (Finset.mem_union_left _ h))⟩) := congrArg φ.objEquiv.symm (Subtype.ext rfl)
              exact (congrArg Subtype.val h).trans
                (congrArg Subtype.val (φ.objEquiv.symm_apply_apply _))
            right_inv := fun q ↦ Subtype.ext <| by
              dsimp
              have h : φ.objEquiv ⟨(φ.objEquiv.symm ⟨q.val, _⟩).val, _⟩ =
                  φ.objEquiv (φ.objEquiv.symm ⟨q.val, fun h ↦ q.property (Finset.mem_coe.mpr
                    (Finset.mem_union_left _ h))⟩) := congrArg φ.objEquiv (Subtype.ext rfl)
              exact (congrArg Subtype.val h).trans
                (congrArg Subtype.val (φ.objEquiv.apply_symm_apply _)) }
        homEquiv := fun {a b} ↦
          φ.homEquiv
            (a := ⟨a.val, fun h ↦ a.property (Finset.mem_coe.mpr (Finset.mem_union_left _ h))⟩)
            (b := ⟨b.val, fun h ↦ b.property (Finset.mem_coe.mpr (Finset.mem_union_left _ h))⟩) }
    have hFr₁_src (p : U₁) :
        p ∈ frontierFinset K₁' ↔
          ∃ hp : p ∉ (K₁' : Set U₁), IsEmpty (Costar (⟨p, hp⟩ : ComplSubquiver (K₁' : Set U₁))) :=
      ⟨fun hp ↦ ⟨fun h ↦ (mem_frontierFinset.mp hp).1 (Finset.mem_coe.mp h),
          (frontier_equiv_compl_sources hroot₁' ⟨p, _⟩).mp hp⟩,
        fun ⟨hp, hs⟩ ↦ (frontier_equiv_compl_sources hroot₁' ⟨p, hp⟩).mpr hs⟩
    let frEquiv : frontierFinset K₁' ≃ frontierFinset K₂' :=
      { toFun := fun p ↦
          have hp := (hFr₁_src p.val).mp p.property
          let q' := φ'.objEquiv ⟨p.val, hp.1⟩
          ⟨q'.val, (frontier_equiv_compl_sources hroot₂' q').mpr <| by
            refine ⟨fun ⟨a, ea⟩ ↦ hp.2.false ⟨φ'.objEquiv.symm a, ?_⟩⟩
            exact φ'.homEquiv.symm (homOfEq ea (φ'.objEquiv.apply_symm_apply a).symm rfl)⟩
        invFun := fun q ↦
          have hq : q.val ∉ (K₂' : Set U₂) := fun h ↦
            (mem_frontierFinset.mp q.property).1 (Finset.mem_coe.mp h)
          let hs := (frontier_equiv_compl_sources hroot₂' ⟨q.val, hq⟩).mp q.property
          let p' := φ'.objEquiv.symm ⟨q.val, hq⟩
          ⟨p'.val, (frontier_equiv_compl_sources hroot₁' p').mpr <| by
            refine ⟨fun ⟨a, ea⟩ ↦ hs.false ⟨φ'.objEquiv a, ?_⟩⟩
            exact homOfEq (φ'.homEquiv ea) rfl (φ'.objEquiv.apply_symm_apply ⟨q.val, hq⟩)⟩
        left_inv := fun p ↦ Subtype.ext <| by
          dsimp
          have h : φ'.objEquiv.symm ⟨(φ'.objEquiv ⟨p.val, _⟩).val, _⟩ =
              φ'.objEquiv.symm (φ'.objEquiv ⟨p.val, (hFr₁_src p.val).mp p.property |>.1⟩) :=
            congrArg φ'.objEquiv.symm (Subtype.ext rfl)
          exact (congrArg Subtype.val h).trans
            (congrArg Subtype.val (φ'.objEquiv.symm_apply_apply _))
        right_inv := fun q ↦ Subtype.ext <| by
          dsimp
          have h : φ'.objEquiv ⟨(φ'.objEquiv.symm ⟨q.val, _⟩).val, _⟩ =
              φ'.objEquiv (φ'.objEquiv.symm ⟨q.val, fun h ↦
                (mem_frontierFinset.mp q.property).1 (Finset.mem_coe.mp h)⟩) :=
            congrArg φ'.objEquiv (Subtype.ext rfl)
          exact (congrArg Subtype.val h).trans
            (congrArg Subtype.val (φ'.objEquiv.apply_symm_apply _)) }
    have hTargetMatch (p : frontierFinset K₁') :
        graphMonoidMapOfEquiv eD (multiTargetGM ρ₁ p.val.target) =
          multiTargetGM ρ₂ (frEquiv p).val.target := by
      have hp_nr : p.val ≠ rt₁ := fun h ↦ (mem_frontierFinset.mp p.property).1 (h ▸ hroot₁')
      have hq_nr : (frEquiv p).val ≠ rt₂ :=
        fun h ↦ (mem_frontierFinset.mp (frEquiv p).property).1 (h ▸ hroot₂')
      have hp_tar := multiSpider_target_ne_root hp_nr
      have hq_tar := multiSpider_target_ne_root hq_nr
      let a := multiSpiderNonRootToDU p.val.target hp_tar
      let b := multiSpiderNonRootToDU (frEquiv p).val.target hq_tar
      have e_ab : RootedEquiv (UnfoldingVertex a) (unfoldingRoot a)
          (UnfoldingVertex b) (unfoldingRoot b) :=
        ((unfoldingEquivNonRootToDU p.val.target hp_tar).symm.trans
          (path_of_complSubquiver_equiv_reach hK₁'_pc hK₂'_pc φ'
            ⟨p.val, fun h ↦ (mem_frontierFinset.mp p.property).1 (Finset.mem_coe.mp h)⟩).some).trans
          (unfoldingEquivNonRootToDU (frEquiv p).val.target hq_tar)
      have heD_ab : eD.objEquiv a = b :=
        (isNonRedundant_iff_unfolding_injective (DisjointUnionQuiver G₂)).mp hNR₂ _ _
          ⟨((hForw a).choose_spec.some.symm.trans e_ab)⟩
      have hLHS : multiTargetGM ρ₁ p.val.target = GraphMonoid.of a := by
        dsimp [a]
        generalize htp : p.val.target = tx at hp_tar ⊢
        cases tx with
        | root => exact (hp_tar rfl).elim
        | comp _ _ => rfl
      have hRHS : multiTargetGM ρ₂ (frEquiv p).val.target = GraphMonoid.of b := by
        dsimp [b]
        generalize htq : (frEquiv p).val.target = ty at hq_tar ⊢
        cases ty with
        | root => exact (hq_tar rfl).elim
        | comp _ _ => rfl
      rw [hLHS, hRHS, ← heD_ab, graphMonoidMapOfEquiv, GraphMonoid.lift_of]
    have hGlobalSum :
        ∑ i : Fin n₁, ∑ j : Fin (m₁ i),
            GraphMonoid.of (eD.objEquiv ⟨i, ρ₁ i j⟩) =
          ∑ j : Fin n₂, ∑ k : Fin (m₂ j), GraphMonoid.of ⟨j, ρ₂ j k⟩ := by
      have h1 := congrArg (graphMonoidMapOfEquiv eD)
        (frontier_multiTargetGM_sum hNS₁ ρ₁ hK₁'_pc hroot₁')
      rw [map_sum] at h1
      have h1' : ∑ i : Fin n₁, ∑ j : Fin (m₁ i), GraphMonoid.of (eD.objEquiv ⟨i, ρ₁ i j⟩) =
          ∑ p ∈ frontierFinset K₁', graphMonoidMapOfEquiv eD (multiTargetGM ρ₁ p.target) := by
        rw [h1, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [graphMonoidMapOfEquiv, GraphMonoid.lift_of]
      have h2 := frontier_multiTargetGM_sum hNS₂ ρ₂ hK₂'_pc hroot₂'
      rw [h1', ← Finset.sum_coe_sort (frontierFinset K₁'), ← h2,
        ← Finset.sum_coe_sort (frontierFinset K₂')]
      rw [← _root_.Equiv.sum_comp frEquiv
        (fun q : frontierFinset K₂' ↦ multiTargetGM ρ₂ q.val.target)]
      exact Fintype.sum_congr _ _ fun p ↦ hTargetMatch p
    refine ⟨eIdx, eComp, fun i ↦ ?_⟩
    have hProj := congrArg (graphMonoidProjDisjointUnion G₂ (eIdx i)) hGlobalSum
    simp only [map_sum, graphMonoidProjDisjointUnion_of] at hProj
    have hLHS_p : (∑ i' : Fin n₁, ∑ j : Fin (m₁ i'),
          graphMonoidProjDisjointUnion G₂ (eIdx i)
            (GraphMonoid.of (eD.objEquiv ⟨i', ρ₁ i' j⟩))) =
        ∑ j : Fin (m₁ i), GraphMonoid.of ((eComp i).objEquiv (ρ₁ i j)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hzero : (∑ i' ∈ Finset.univ.erase i, ∑ j : Fin (m₁ i'),
            graphMonoidProjDisjointUnion G₂ (eIdx i)
              (GraphMonoid.of (eD.objEquiv ⟨i', ρ₁ i' j⟩))) = 0 :=
        Finset.sum_eq_zero fun i' hi' ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [hCompEq i' (ρ₁ i' j), graphMonoidProjDisjointUnion_of,
            dite_eq_right fun h ↦ absurd (eIdx.injective h) (Finset.mem_erase.mp hi').1]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hCompEq i (ρ₁ i j), graphMonoidProjDisjointUnion_of, dite_eq_left rfl]
    have hRHS_p : (∑ j : Fin n₂, ∑ k : Fin (m₂ j),
          (if h : j = eIdx i then GraphMonoid.of (h ▸ ρ₂ j k) else 0)) =
        ∑ k : Fin (m₂ (eIdx i)), GraphMonoid.of (ρ₂ (eIdx i) k) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (eIdx i))]
      have hzero : (∑ j ∈ Finset.univ.erase (eIdx i), ∑ k : Fin (m₂ j),
            (if h : j = eIdx i then GraphMonoid.of (h ▸ ρ₂ j k) else 0)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k _ ↦
          dite_eq_right fun h ↦ absurd h (Finset.mem_erase.mp hj).1
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left rfl]
    calc ∑ j : Fin (m₁ i), GraphMonoid.of ((eComp i).objEquiv (ρ₁ i j))
        = ∑ i' : Fin n₁, ∑ j : Fin (m₁ i'),
            graphMonoidProjDisjointUnion G₂ (eIdx i)
              (GraphMonoid.of (eD.objEquiv ⟨i', ρ₁ i' j⟩)) := hLHS_p.symm
      _ = ∑ j : Fin n₂, ∑ k : Fin (m₂ j),
            (if h : j = eIdx i then GraphMonoid.of (h ▸ ρ₂ j k) else 0) := by
          simpa [map_sum, graphMonoidProjDisjointUnion_of] using hProj
      _ = ∑ k : Fin (m₂ (eIdx i)), GraphMonoid.of (ρ₂ (eIdx i) k) := hRHS_p
  · rintro ⟨eIdx, eComp, hSum⟩
    have hForest : ∀ i : Fin n₁,
        AlmostIsomorphic (UnfoldingForest (ρ₁ i)) (UnfoldingForest (ρ₂ (eIdx i))) := fun i ↦ by
      have eF : Quiver.Equiv (UnfoldingForest (ρ₁ i))
          (UnfoldingForest (fun j : Fin (m₁ i) ↦ (eComp i).objEquiv (ρ₁ i j))) :=
        DisjointUnionQuiver.reindexEquiv (_root_.Equiv.refl _) fun j ↦
          (unfoldingEquivOfStarBij (eComp i).toPrefunctor (eComp i).star_bijective (ρ₁ i j)).toEquiv
      exact (AlmostIsomorphic.ofEquiv eF).trans
        (almostIsomorphic_unfoldingForest_of_graphMonoid_eq _ _ (hSum i))
    have e1 := almostIsomorphic_unfoldingComplRoot'
      (MultiSpiderGraph.root : MultiSpiderGraph G₁ ρ₁) (unfoldingComplRootMultiSpiderGraphEquiv ρ₁)
    have e2 := DisjointUnionQuiver.almostIsomorphic_of_pointwise
      (G₁ := fun i ↦ UnfoldingForest (ρ₁ i))
      (G₂ := fun j ↦ UnfoldingForest (ρ₂ j)) eIdx hForest
    have e3 := (almostIsomorphic_unfoldingComplRoot'
      (MultiSpiderGraph.root : MultiSpiderGraph G₂ ρ₂)
      (unfoldingComplRootMultiSpiderGraphEquiv ρ₂)).symm
    exact (e1.trans e2).trans e3

/-- **Single-spider almost-isomorphism classification theorem**: two rooted single-component spider
graphs `SpiderGraph V₁ γ₁` and `SpiderGraph V₂ γ₂` (`V₁`, `V₂` nonempty, finite, source-free,
sink-free, weakly connected, and non-redundant) have almost isomorphic unfolding trees if and only
if there exists `e : Quiver.Equiv V₁ V₂` matching the `GraphMonoid` sums
`∑ j, of (e.objEquiv (γ₁ j)) = ∑ k, of (γ₂ k)`. -/
theorem almostIsomorphicUnfoldingTrees_spiderGraph_iff
    {V₁ : Type u₁} {V₂ : Type u₂} [Quiver.{v₁} V₁] [Quiver.{v₂} V₂]
    [Finite V₁] [Finite V₂] [∀ a b : V₁, Finite (a ⟶ b)] [∀ a b : V₂, Finite (a ⟶ b)]
    {m₁ m₂ : ℕ} (γ₁ : Fin m₁ → V₁) (γ₂ : Fin m₂ → V₂)
    (hNE₁ : Nonempty V₁) (hNE₂ : Nonempty V₂)
    (hSrc₁ : IsSourceFree V₁) (hSrc₂ : IsSourceFree V₂)
    (hNS₁ : HasNoSinks V₁) (hNS₂ : HasNoSinks V₂)
    (hW₁ : Subsingleton (WeaklyConnectedComponent V₁))
    (hW₂ : Subsingleton (WeaklyConnectedComponent V₂))
    (hNR₁ : IsNonRedundant V₁) (hNR₂ : IsNonRedundant V₂)
    (hRoot₁ : RootedConnected (SpiderGraph.root : SpiderGraph V₁ γ₁))
    (hRoot₂ : RootedConnected (SpiderGraph.root : SpiderGraph V₂ γ₂)) :
    AlmostIsomorphicUnfoldingTrees
        (SpiderGraph.root : SpiderGraph V₁ γ₁) (SpiderGraph.root : SpiderGraph V₂ γ₂) ↔
      ∃ e : Quiver.Equiv V₁ V₂,
        ∑ j : Fin m₁, GraphMonoid.of (e.objEquiv (γ₁ j)) =
          ∑ k : Fin m₂, GraphMonoid.of (γ₂ k) := by
  let duEquiv₁ : Quiver.Equiv (DisjointUnionQuiver (fun _ : Fin 1 ↦ V₁)) V₁ :=
    { objEquiv := ⟨fun a ↦ a.val, fun u ↦ ⟨0, u⟩,
        fun ⟨i, u⟩ ↦ by cases Fin.eq_zero i; rfl, fun _ ↦ rfl⟩
      homEquiv := fun {a b} ↦ by
        rcases a with ⟨i, u⟩; rcases b with ⟨j, w⟩
        cases Fin.eq_zero i; cases Fin.eq_zero j
        exact DisjointUnionQuiver.homDiagEquiv (fun _ : Fin 1 ↦ V₁) 0 u w }
  let duEquiv₂ : Quiver.Equiv (DisjointUnionQuiver (fun _ : Fin 1 ↦ V₂)) V₂ :=
    { objEquiv := ⟨fun a ↦ a.val, fun u ↦ ⟨0, u⟩,
        fun ⟨i, u⟩ ↦ by cases Fin.eq_zero i; rfl, fun _ ↦ rfl⟩
      homEquiv := fun {a b} ↦ by
        rcases a with ⟨i, u⟩; rcases b with ⟨j, w⟩
        cases Fin.eq_zero i; cases Fin.eq_zero j
        exact DisjointUnionQuiver.homDiagEquiv (fun _ : Fin 1 ↦ V₂) 0 u w }
  have hNRD₁ : IsNonRedundant (DisjointUnionQuiver (fun _ : Fin 1 ↦ V₁)) :=
    IsNonRedundant.ofEquiv duEquiv₁ hNR₁
  have hNRD₂ : IsNonRedundant (DisjointUnionQuiver (fun _ : Fin 1 ↦ V₂)) :=
    IsNonRedundant.ofEquiv duEquiv₂ hNR₂
  let e1 := MultiSpiderGraph.oneEquivSpiderGraph γ₁
  let e2 := MultiSpiderGraph.oneEquivSpiderGraph γ₂
  have hRm₁ :
      RootedConnected
        (MultiSpiderGraph.root : MultiSpiderGraph (fun _ : Fin 1 ↦ V₁) (fun _ ↦ γ₁)) :=
    RootedConnected.ofRootedEquiv e1 hRoot₁
  have hRm₂ :
      RootedConnected
        (MultiSpiderGraph.root : MultiSpiderGraph (fun _ : Fin 1 ↦ V₂) (fun _ ↦ γ₂)) :=
    RootedConnected.ofRootedEquiv e2 hRoot₂
  have hm := almostIsomorphicUnfoldingTrees_multiSpider_iff
    (fun _ : Fin 1 ↦ γ₁) (fun _ : Fin 1 ↦ γ₂)
    (fun _ ↦ hNE₁) (fun _ ↦ hNE₂) (fun _ ↦ hSrc₁) (fun _ ↦ hSrc₂)
    (fun _ ↦ hNS₁) (fun _ ↦ hNS₂) (fun _ ↦ hW₁) (fun _ ↦ hW₂) hNRD₁ hNRD₂ hRm₁ hRm₂
  have hBridge : AlmostIsomorphicUnfoldingTrees
        (SpiderGraph.root : SpiderGraph V₁ γ₁) (SpiderGraph.root : SpiderGraph V₂ γ₂) ↔
      AlmostIsomorphicUnfoldingTrees
        (MultiSpiderGraph.root : MultiSpiderGraph (fun _ : Fin 1 ↦ V₁) (fun _ ↦ γ₁))
        (MultiSpiderGraph.root : MultiSpiderGraph (fun _ : Fin 1 ↦ V₂) (fun _ ↦ γ₂)) :=
    ⟨fun h ↦ ((AlmostIsomorphicUnfoldingTrees.ofRootedEquiv e1).trans h).trans
        (AlmostIsomorphicUnfoldingTrees.ofRootedEquiv e2).symm,
      fun h ↦ ((AlmostIsomorphicUnfoldingTrees.ofRootedEquiv e1).symm.trans h).trans
        (AlmostIsomorphicUnfoldingTrees.ofRootedEquiv e2)⟩
  rw [hBridge, hm]
  constructor
  · rintro ⟨_, eComp, hSum⟩
    refine ⟨eComp 0, ?_⟩
    simpa [Fin.eq_zero] using hSum 0
  · rintro ⟨e, hSum⟩
    exact ⟨_root_.Equiv.refl _, fun _ ↦ e, fun _ ↦ hSum⟩

end SpiderClassificationTheorem

/-! ### 3. Sharpness Witnesses -/

section SharpnessWitnesses

/-- Sharpness witness: omitting `IsSourceFree` allows two non-isomorphic finite, sink-free,
weakly connected, non-redundant quivers (`Bool` with `false →² true, true →¹ true` vs `Unit` with
`1` self-loop) to produce almost isomorphic spider unfolding trees. -/
theorem exists_spiderGraph_almostIsomorphic_nonIso_without_isSourceFree :
    ∃ (V₁ V₂ : Type) (_ : Quiver.{0} V₁) (_ : Quiver.{0} V₂)
      (_ : Fintype V₁) (_ : Fintype V₂)
      (_ : ∀ a b : V₁, Fintype (a ⟶ b)) (_ : ∀ a b : V₂, Fintype (a ⟶ b))
      (m₁ m₂ : ℕ) (γ₁ : Fin m₁ → V₁) (γ₂ : Fin m₂ → V₂),
      Nonempty V₁ ∧ Nonempty V₂ ∧ HasNoSinks V₁ ∧ HasNoSinks V₂ ∧
      Subsingleton (WeaklyConnectedComponent V₁) ∧ Subsingleton (WeaklyConnectedComponent V₂) ∧
      IsNonRedundant V₁ ∧ IsNonRedundant V₂ ∧
      RootedConnected (SpiderGraph.root : SpiderGraph V₁ γ₁) ∧
      RootedConnected (SpiderGraph.root : SpiderGraph V₂ γ₂) ∧
      AlmostIsomorphicUnfoldingTrees
        (SpiderGraph.root : SpiderGraph V₁ γ₁) (SpiderGraph.root : SpiderGraph V₂ γ₂) ∧
      ¬ IsSourceFree V₁ ∧ IsEmpty (Quiver.Equiv V₁ V₂) := by
  let qBad : Quiver.{0} Bool :=
    { Hom := fun a b ↦ match a, b with
        | false, true => Bool
        | true, true => Unit
        | _, _ => PEmpty.{1} }
  let qOne : Quiver.{0} Unit := { Hom := fun _ _ ↦ Unit }
  let : Quiver.{0} Bool := qBad
  let : Quiver.{0} Unit := qOne
  have hF₁ : ∀ a b : Bool, Fintype (a ⟶ b) := fun
    | false, false => inferInstanceAs (Fintype PEmpty)
    | false, true => inferInstanceAs (Fintype Bool)
    | true, false => inferInstanceAs (Fintype PEmpty)
    | true, true => inferInstanceAs (Fintype Unit)
  have hF₂ : ∀ a b : Unit, Fintype (a ⟶ b) := fun _ _ ↦ inferInstanceAs (Fintype Unit)
  let γ₁ : Fin 1 → Bool := fun _ ↦ false
  let γ₂ : Fin 2 → Unit := fun _ ↦ ()
  have hNS₁ : HasNoSinks Bool := (hasNoSinks_iff_nonempty_star Bool).mpr fun
    | false => ⟨⟨true, false⟩⟩
    | true => ⟨⟨true, ()⟩⟩
  have hNS₂ : HasNoSinks Unit := (hasNoSinks_iff_nonempty_star Unit).mpr fun () ↦ ⟨⟨(), ()⟩⟩
  have hW₁ : Subsingleton (WeaklyConnectedComponent Bool) := ⟨fun x y ↦ by
    rcases Quotient.exists_rep x with ⟨_ | _, rfl⟩
    · rcases Quotient.exists_rep y with ⟨_ | _, rfl⟩
      · rfl
      · exact TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom (false : (false : Bool) ⟶ true)
    · rcases Quotient.exists_rep y with ⟨_ | _, rfl⟩
      · exact (TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom
          (false : (false : Bool) ⟶ true)).symm
      · rfl⟩
  have hW₂ : Subsingleton (WeaklyConnectedComponent Unit) := ⟨fun x y ↦ by
    rcases Quotient.exists_rep x with ⟨⟨⟩, rfl⟩; rcases Quotient.exists_rep y with ⟨⟨⟩, rfl⟩; rfl⟩
  have hcardF : Fintype.card (Star false) = 2 := by
    simpa using Fintype.card_congr
      (⟨fun | ⟨false, e⟩ => PEmpty.elim e | ⟨true, b⟩ => b, fun b ↦ ⟨true, b⟩,
        fun | ⟨false, e⟩ => PEmpty.elim e | ⟨true, _⟩ => rfl, fun _ ↦ rfl⟩ : Star false ≃ Bool)
  have hcardT : Fintype.card (Star true) = 1 := by
    simpa using Fintype.card_congr
      (⟨fun | ⟨false, e⟩ => PEmpty.elim e | ⟨true, ()⟩ => (), fun () ↦ ⟨true, ()⟩,
        fun | ⟨false, e⟩ => PEmpty.elim e | ⟨true, ()⟩ => rfl, fun () ↦ rfl⟩ : Star true ≃ Unit)
  have hNR₁ : IsNonRedundant Bool := fun rel u w h ↦ by
    cases u <;> cases w
    · rfl
    · have hc := Fintype.card_congr (rel.starEquiv h); omega
    · have hc := Fintype.card_congr (rel.starEquiv h); omega
    · rfl
  have hNR₂ : IsNonRedundant Unit := fun _ u w _ ↦ by cases u; cases w; rfl
  have e0₁ : (SpiderGraph.root : SpiderGraph Bool γ₁) ⟶ .inl false := ULift.up ⟨0, rfl⟩
  have e0₂ : (SpiderGraph.root : SpiderGraph Unit γ₂) ⟶ .inl () := ULift.up ⟨0, rfl⟩
  have hRoot₁ : RootedConnected (SpiderGraph.root : SpiderGraph Bool γ₁) :=
    ⟨fun
      | .root => ⟨.nil⟩
      | .inl false => ⟨e0₁.toPath⟩
      | .inl true => ⟨e0₁.toPath.cons
          (false : (SpiderGraph.inl false : SpiderGraph Bool γ₁) ⟶ .inl true)⟩⟩
  have hRoot₂ : RootedConnected (SpiderGraph.root : SpiderGraph Unit γ₂) :=
    ⟨fun
      | .root => ⟨.nil⟩
      | .inl () => ⟨e0₂.toPath⟩⟩
  have hNSrc : ¬ IsSourceFree Bool := fun h ↦ by
    obtain ⟨_ | _, e⟩ := h false <;> exact PEmpty.elim e
  have hEmpty : IsEmpty (Quiver.Equiv Bool Unit) := ⟨fun e ↦ by
    have := Fintype.card_congr e.objEquiv; simp at this⟩
  have hAlmost : AlmostIsomorphicUnfoldingTrees
      (SpiderGraph.root : SpiderGraph Bool γ₁) (SpiderGraph.root : SpiderGraph Unit γ₂) := by
    let eUnit : Quiver.Equiv (DisjointUnionQuiver (fun _ : Unit ↦ UnfoldingVertex (false : Bool)))
        (UnfoldingVertex (false : Bool)) :=
      { objEquiv := ⟨fun a ↦ a.val, fun p ↦ ⟨(), p⟩, fun ⟨(), _⟩ ↦ rfl, fun _ ↦ rfl⟩
        homEquiv := fun {a b} ↦ by
          rcases a with ⟨⟨⟩, pa⟩; rcases b with ⟨⟨⟩, pb⟩
          exact DisjointUnionQuiver.homDiagEquiv (fun _ : Unit ↦ UnfoldingVertex (false : Bool))
            () pa pb }
    let eF1 : Quiver.Equiv (UnfoldingForest γ₁) (UnfoldingVertex (false : Bool)) :=
      (DisjointUnionQuiver.reindexEquiv
        (⟨fun _ ↦ (), fun _ ↦ 0, fun i ↦ (Fin.eq_zero i).symm, fun () ↦ rfl⟩ : Fin 1 ≃ Unit)
        fun _ ↦ Quiver.Equiv.refl _).comp eUnit
    let eS : Star (false : Bool) ≃ Fin 2 :=
      ⟨fun | ⟨false, e⟩ => PEmpty.elim e | ⟨true, b⟩ => cond b 0 1,
        fun | 0 => ⟨true, true⟩ | 1 => ⟨true, false⟩,
        fun | ⟨false, e⟩ => PEmpty.elim e | ⟨true, true⟩ => rfl | ⟨true, false⟩ => rfl,
        fun | 0 => rfl | 1 => rfl⟩
    let φ1 : Unit ⥤q Bool := { obj := fun () ↦ true, map := fun () ↦ () }
    have hbij1 : ∀ u : Unit, Function.Bijective (φ1.star u) := fun () ↦
      ⟨fun ⟨(), ()⟩ ⟨(), ()⟩ _ ↦ rfl,
        fun | ⟨false, e⟩ => PEmpty.elim e | ⟨true, ()⟩ => ⟨⟨(), ()⟩, rfl⟩⟩
    have eTrueOne : RootedEquiv (UnfoldingVertex (true : Bool)) (unfoldingRoot true)
        (UnfoldingVertex ((): Unit)) (unfoldingRoot ()) :=
      (unfoldingEquivOfStarBij φ1 hbij1 ()).symm
    let eF2 : Quiver.Equiv (UnfoldingForest (fun s : Star (false : Bool) ↦ s.1))
        (UnfoldingForest γ₂) :=
      DisjointUnionQuiver.reindexEquiv eS fun s ↦ by
        rcases s with ⟨_ | _, e⟩
        · exact PEmpty.elim e
        · exact eTrueOne.toEquiv
    have a1 : AlmostIsomorphic (UnfoldingVertex (SpiderGraph.root : SpiderGraph Bool γ₁))
        (UnfoldingVertex (false : Bool)) :=
      almostIsomorphic_unfoldingComplRoot' _
        ((unfoldingComplRootSpiderGraphEquiv γ₁).comp eF1)
    have a2 : AlmostIsomorphic (UnfoldingVertex (false : Bool)) (UnfoldingForest γ₂) :=
      almostIsomorphic_unfoldingComplRoot' _ ((unfoldingComplRootEquiv false).comp eF2)
    have a3 : AlmostIsomorphic (UnfoldingForest γ₂)
        (UnfoldingVertex (SpiderGraph.root : SpiderGraph Unit γ₂)) :=
      (almostIsomorphic_unfoldingComplRoot' _ (unfoldingComplRootSpiderGraphEquiv γ₂)).symm
    exact (a1.trans a2).trans a3
  exact ⟨Bool, Unit, qBad, qOne, inferInstance, inferInstance, hF₁, hF₂, 1, 2, γ₁, γ₂,
    ⟨false⟩, ⟨()⟩, hNS₁, hNS₂, hW₁, hW₂, hNR₁, hNR₂, hRoot₁, hRoot₂, hAlmost, hNSrc, hEmpty⟩

/-- Sharpness witness: non-redundancy (`IsNonRedundant V`) of the base quiver does not imply
non-redundancy of the spider graph `SpiderGraph V γ`. -/
theorem exists_spiderGraph_not_isNonRedundant_with_complRoot_isNonRedundant :
    ∃ (V : Type) (_ : Quiver.{0} V) (_ : Fintype V) (_ : ∀ a b : V, Fintype (a ⟶ b))
      (m : ℕ) (γ : Fin m → V),
      Nonempty V ∧ IsSourceFree V ∧ HasNoSinks V ∧
      Subsingleton (WeaklyConnectedComponent V) ∧ IsNonRedundant V ∧
      RootedConnected (SpiderGraph.root : SpiderGraph V γ) ∧
      ¬ IsNonRedundant (SpiderGraph V γ) := by
  let qOne : Quiver.{0} Unit := { Hom := fun _ _ ↦ Unit }
  let : Quiver.{0} Unit := qOne
  let γ : Fin 1 → Unit := fun _ ↦ ()
  have hSrc : IsSourceFree Unit := fun () ↦ ⟨⟨(), ()⟩⟩
  have hNS : HasNoSinks Unit := (hasNoSinks_iff_nonempty_star Unit).mpr fun () ↦ ⟨⟨(), ()⟩⟩
  have hW : Subsingleton (WeaklyConnectedComponent Unit) := ⟨fun x y ↦ by
    rcases Quotient.exists_rep x with ⟨⟨⟩, rfl⟩; rcases Quotient.exists_rep y with ⟨⟨⟩, rfl⟩; rfl⟩
  have hNR : IsNonRedundant Unit := fun _ u w _ ↦ by cases u; cases w; rfl
  have e0 : (SpiderGraph.root : SpiderGraph Unit γ) ⟶ .inl () := ULift.up ⟨0, rfl⟩
  have hRoot : RootedConnected (SpiderGraph.root : SpiderGraph Unit γ) :=
    ⟨fun
      | .root => ⟨.nil⟩
      | .inl () => ⟨e0.toPath⟩⟩
  let φ : SpiderGraph Unit γ ⥤q Unit :=
    { obj := fun _ ↦ ()
      map := fun _ ↦ () }
  have hbij : ∀ x : SpiderGraph Unit γ, Function.Bijective (φ.star x) := by
    rintro (_ | ⟨⟩)
    · refine ⟨fun x y _ ↦ ?_, fun ⟨(), ()⟩ ↦ ⟨⟨.inl (), ULift.up ⟨0, rfl⟩⟩, rfl⟩⟩
      rcases x with ⟨_ | ⟨⟩, a⟩ <;> rcases y with ⟨_ | ⟨⟩, b⟩
      · exact PEmpty.elim a
      · exact PEmpty.elim a
      · exact PEmpty.elim b
      · rcases a with ⟨⟨ia, _⟩⟩; rcases b with ⟨⟨ib, _⟩⟩
        cases Fin.eq_zero ia; cases Fin.eq_zero ib; rfl
    · refine ⟨fun x y _ ↦ ?_, fun ⟨(), ()⟩ ↦ ⟨⟨.inl (), ()⟩, rfl⟩⟩
      rcases x with ⟨_ | ⟨⟩, a⟩ <;> rcases y with ⟨_ | ⟨⟩, b⟩
      · exact PEmpty.elim a
      · exact PEmpty.elim a
      · exact PEmpty.elim b
      · cases a; cases b; rfl
  obtain ⟨rel, ψ, hobj, _⟩ :=
    necQuotientEquivOfSurjectiveStarBij φ (fun | () => ⟨.root, rfl⟩) hbij
  have hNotNR : ¬ IsNonRedundant (SpiderGraph Unit γ) := fun h ↦ by
    have heq : NecQuotient.mk rel (SpiderGraph.root : SpiderGraph Unit γ) =
        NecQuotient.mk rel (.inl ()) :=
      ψ.objEquiv.injective (by simp [hobj])
    have hcontra := h rel .root (.inl ()) ((NecQuotient.mk_eq_iff rel).mp heq)
    cases hcontra
  exact ⟨Unit, qOne, inferInstance, fun _ _ ↦ inferInstanceAs (Fintype Unit), 1, γ,
    ⟨()⟩, hSrc, hNS, hW, hNR, hRoot, hNotNR⟩

end SharpnessWitnesses

end Quiver
