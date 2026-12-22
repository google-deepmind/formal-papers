/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Projectivization.LineSpread
public import PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice

/-!
# Projective Line-Parallelisms, Collineations, and Binary FTGP

Line-parallelisms (resolutions of the line set of $\mathrm{PG}(n, q)$ into line-spreads),
projective collineations, parallelism equivalence, and the Fundamental Theorem of Projective
Geometry over $\mathbb{F}_2$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Line-parallelisms (`Projectivization.IsLineParallelism`)**: pairwise disjointness
  (`Projectivization.IsLineParallelism.pairwiseDisjoint`), exact parallelism cardinality
  `qBinom q n 1` (`Projectivization.IsLineParallelism.natCard_eq`), and construction of a
  line-parallelism from a proper intersecting-line coloring
  (`Projectivization.isLineParallelism_of_lineColoring`).
- **Projective collineations (`Projectivization.Collineation`)**: group structure, equivalence
  with join-line-preserving collineations (`Projectivization.Collineation.isCollineation`,
  `Projectivization.Collineation.ofIsCollineation`,
  `Projectivization.isCollineation_iff_exists_collineation`), induced action on projective
  subspaces (`Projectivization.Collineation.mapSubspace`,
  `Projectivization.Collineation.mapSubspace_eq_subspaceOrderIso`) and lines
  (`Projectivization.Collineation.mapLine`), and preservation of line-spreads and
  line-parallelisms.
- **Equivalence of line-parallelisms (`Projectivization.AreEquivalentParallelisms`)**: equivalence
  relation (`refl`, `symm`, `trans`) and cardinality invariance
  (`Projectivization.AreEquivalentParallelisms.natCard_eq`).
- **Linear automorphisms and binary FTGP (`Projectivization.Collineation.ofLinearEquiv`,
  `Projectivization.Collineation.linearEquivZModTwo`)**: embedding of `V ≃ₗ[K] V` into
  `Collineation K V` and the group isomorphism
  `Collineation (ZMod 2) V ≃* (V ≃ₗ[ZMod 2] V)`.

## Main definitions

- `Projectivization.IsLineParallelism`: line-parallelism predicate on sets of projective subspace
  families.
- `Projectivization.Collineation`, `Projectivization.Collineation.id`,
  `Projectivization.Collineation.symm`, `Projectivization.Collineation.comp`,
  `Projectivization.Collineation.ofIsCollineation`: projective collineation group and constructor
  from `Projectivization.IsCollineation`.
- `Projectivization.Collineation.mapSubspace`, `Projectivization.Collineation.mapLine`: actions
  of collineations on projective subspaces and lines.
- `Projectivization.AreEquivalentParallelisms`: collineation equivalence of line-parallelisms.
- `Projectivization.Collineation.ofLinearEquiv`,
  `Projectivization.Collineation.linearEquivZModTwo`: linear-automorphism embedding and the
  binary FTGP group isomorphism `Projectivization.Collineation (ZMod 2) V ≃* (V ≃ₗ[ZMod 2] V)`.

## Main results

- `Projectivization.IsLineParallelism.pairwiseDisjoint`,
  `Projectivization.IsLineParallelism.disjoint_of_ne`,
  `Projectivization.IsLineParallelism.natCard_eq`,
  `Projectivization.isLineParallelism_of_lineColoring`: disjointness, exact cardinality
  $\genfrac{[}{]}{0pt}{}{n}{1}_q$, and equivalence with intersecting-line colorings.
- `Projectivization.Collineation.isCollineation`,
  `Projectivization.isCollineation_iff_exists_collineation`,
  `Projectivization.Collineation.mapSubspace_eq_subspaceOrderIso`,
  `Projectivization.Collineation.isLineSpread_mapSubspace`,
  `Projectivization.Collineation.isLineParallelism_mapSubspace`: equivalence with
  `Projectivization.IsCollineation`, identification with `subspaceOrderIso`, and preservation of
  line-spreads and line-parallelisms.
- `Projectivization.AreEquivalentParallelisms.refl`,
  `Projectivization.AreEquivalentParallelisms.symm`,
  `Projectivization.AreEquivalentParallelisms.trans`,
  `Projectivization.AreEquivalentParallelisms.natCard_eq`: equivalence relation and cardinality
  invariance for line-parallelisms.
- `Projectivization.Collineation.linearEquivZModTwo_apply_of_ne`,
  `Projectivization.Collineation.linearEquivZModTwo_symm_apply`: evaluation formulas for the
  binary FTGP isomorphism.

## References

- [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II
  (Linear Algebra), ISBN 3-540-64243-9, Zbl 0904.00001.
- [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. III & Ch. V, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
- [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch.
  3–4, ISBN 1-85233-587-4, Zbl 1003.00001.
- E. Artin, *Geometric Algebra*, Interscience Publishers, New York, 1957, Ch. II.
- A. Beutelspacher and U. Rosenbaum, *Projective Geometry: From Foundations to Applications*,
  Cambridge University Press, Cambridge, 1998, Ch. 2 and Ch. 4.
- J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford Mathematical
  Monographs, Oxford University Press, New York, 1998, Ch. 4 and Ch. 17.
* Philipp Heering, Vladislav Taranchuk, *Line-parallelisms of PG$(n, 2)$ from Preparata-like
  codes*, arXiv:2508.19901 (2025) (source licensed under CC BY 4.0).

## Tags

projective geometry, line parallelism, line spread, collineation, fundamental theorem of
projective geometry
-/

public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

section LineParallelisms

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A set `P : Set (Set (Projectivization.Subspace K V))` of sets of projective subspaces is a
*line-parallelism* (`Projectivization.IsLineParallelism`) if every element of `P` is a
line-spread and every projective line belongs to a unique spread in `P`. -/
@[expose]
def IsLineParallelism (P : Set (Set (Projectivization.Subspace K V))) : Prop :=
  (∀ S ∈ P, IsLineSpread S) ∧ ∀ L : Projectivization.Subspace K V, IsLine L → ∃! S ∈ P, L ∈ S

/-- Definitional unfolding of `Projectivization.IsLineParallelism`. -/
lemma isLineParallelism_def (P : Set (Set (Projectivization.Subspace K V))) :
    IsLineParallelism P =
      ((∀ S ∈ P, IsLineSpread S) ∧
        ∀ L : Projectivization.Subspace K V, IsLine L → ∃! S ∈ P, L ∈ S) :=
  rfl

/-- Characterization of `Projectivization.IsLineParallelism`. -/
lemma isLineParallelism_iff {P : Set (Set (Projectivization.Subspace K V))} :
    IsLineParallelism P ↔
      (∀ S ∈ P, IsLineSpread S) ∧
        ∀ L : Projectivization.Subspace K V, IsLine L → ∃! S ∈ P, L ∈ S :=
  Iff.rfl

/-- Every member of a line-parallelism is a line-spread. -/
lemma IsLineParallelism.isLineSpread {P : Set (Set (Projectivization.Subspace K V))}
    (hP : IsLineParallelism P) {S : Set (Projectivization.Subspace K V)} (hS : S ∈ P) :
    IsLineSpread S :=
  hP.1 S hS

/-- Every projective line belongs to a unique line-spread in a line-parallelism `P`. -/
lemma IsLineParallelism.existsUnique_mem {P : Set (Set (Projectivization.Subspace K V))}
    (hP : IsLineParallelism P) {L : Projectivization.Subspace K V} (hL : IsLine L) :
    ∃! S ∈ P, L ∈ S :=
  hP.2 L hL

/-- Distinct line-spreads in a line-parallelism are pairwise disjoint. -/
lemma IsLineParallelism.pairwiseDisjoint {P : Set (Set (Projectivization.Subspace K V))}
    (hP : IsLineParallelism P) :
    P.PairwiseDisjoint (fun S : Set (Projectivization.Subspace K V) ↦ S) := by
  intro S₁ hS₁ S₂ hS₂ hne
  change Disjoint S₁ S₂
  rw [Set.disjoint_left]
  intro L hL₁ hL₂
  exact hne
    ((hP.existsUnique_mem ((hP.isLineSpread hS₁).isLine hL₁)).unique ⟨hS₁, hL₁⟩ ⟨hS₂, hL₂⟩)

/-- Two distinct line-spreads in a line-parallelism are disjoint. -/
lemma IsLineParallelism.disjoint_of_ne {P : Set (Set (Projectivization.Subspace K V))}
    (hP : IsLineParallelism P) {S₁ S₂ : Set (Projectivization.Subspace K V)}
    (hS₁ : S₁ ∈ P) (hS₂ : S₂ ∈ P) (hne : S₁ ≠ S₂) : Disjoint S₁ S₂ :=
  hP.pairwiseDisjoint hS₁ hS₂ hne

private lemma natCard_lines_through_point [Finite K] [FiniteDimensional K V]
    (p : ℙ K V) {n : ℕ} (hn : Module.finrank K V = n + 1) :
    Nat.card { L : Projectivization.Subspace K V // IsLine L ∧ p ∈ L } =
      qBinom (Nat.card K) n 1 := by
  let e : { L : Projectivization.Subspace K V // IsLine L ∧ p ∈ L } ≃
      { M : Submodule K V //
        p.submodule ≤ M ∧ M ≤ ⊤ ∧ Module.finrank K M = Module.finrank K p.submodule + 1 } :=
    { toFun := fun ⟨L, hL, hpL⟩ ↦ ⟨L.submodule, (mem_subspace_iff_submodule_le L p).mp hpL, le_top,
        by rw [isLine_iff.mp hL, p.finrank_submodule]⟩
      invFun := fun ⟨M, hpM, _, hdim⟩ ↦
        ⟨M.projectivization, by
          rw [isLine_iff, Subspace.submodule.apply_symm_apply, hdim, p.finrank_submodule],
          by
          rw [mem_subspace_iff_submodule_le, Subspace.submodule.apply_symm_apply]
          exact hpM⟩
      left_inv := fun ⟨L, _, _⟩ ↦ by
        ext1
        exact Subspace.submodule.symm_apply_apply L
      right_inv := fun ⟨M, _, _, _⟩ ↦ by
        ext1
        exact Subspace.submodule.apply_symm_apply M }
  rw [Nat.card_congr e,
    Submodule.natCard_le_and_le_and_finrank_eq (F := K) (V := V) (u := p.submodule)
      (a := ⊤) le_top 1,
    finrank_top, p.finrank_submodule, hn, Nat.add_sub_cancel]

/-- Over a finite division ring `K` of cardinality `q = Nat.card K`, any line-parallelism `P` in
`ℙ K V` (with `Module.finrank K V = n + 1` and `1 ≤ n`) has cardinality `qBinom q n 1`. -/
theorem IsLineParallelism.natCard_eq [Finite K] [FiniteDimensional K V]
    {P : Set (Set (Projectivization.Subspace K V))} (hP : IsLineParallelism P)
    {n : ℕ} (hn : Module.finrank K V = n + 1) (hn1 : 1 ≤ n) :
    Nat.card P = qBinom (Nat.card K) n 1 := by
  have hpos : 0 < Module.finrank K V := by omega
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨p⟩ := (inferInstance : Nonempty (ℙ K V))
  let e : P ≃ { L : Projectivization.Subspace K V // IsLine L ∧ p ∈ L } :=
    { toFun := fun S ↦
        let h := (hP.isLineSpread S.property).existsUnique_mem p
        ⟨h.choose, (hP.isLineSpread S.property).isLine h.choose_spec.1.1, h.choose_spec.1.2⟩
      invFun := fun L ↦
        ⟨(hP.existsUnique_mem L.property.1).choose,
          (hP.existsUnique_mem L.property.1).choose_spec.1.1⟩
      left_inv := fun ⟨S, hS⟩ ↦ by
        ext1
        have h := (hP.isLineSpread hS).existsUnique_mem p
        have hL_line : IsLine h.choose := (hP.isLineSpread hS).isLine h.choose_spec.1.1
        exact (hP.existsUnique_mem hL_line).unique
          (hP.existsUnique_mem hL_line).choose_spec.1 ⟨hS, h.choose_spec.1.1⟩
      right_inv := fun ⟨L, hL, hpL⟩ ↦ by
        ext1
        have h := hP.existsUnique_mem hL
        have hS_par : h.choose ∈ P := h.choose_spec.1.1
        exact ((hP.isLineSpread hS_par).existsUnique_mem p).unique
          ((hP.isLineSpread hS_par).existsUnique_mem p).choose_spec.1 ⟨h.choose_spec.1.2, hpL⟩ }
  rw [Nat.card_congr e, natCard_lines_through_point p hn]

/-- A coloring `c : Line K V → α` of the lines of `ℙ K V` (`Module.finrank K V = n + 1`, `1 ≤ n`)
with `Nat.card α = qBinom (Nat.card K) n 1` such that intersecting lines receive distinct colors
induces a line-parallelism `Set.range colorClass` with `colorClass` injective. -/
theorem isLineParallelism_of_lineColoring [Finite K] [FiniteDimensional K V]
    {n : ℕ} (hn : Module.finrank K V = n + 1) (hn1 : 1 ≤ n)
    {α : Type*} [Finite α] (hα : Nat.card α = qBinom (Nat.card K) n 1)
    (c : Line K V → α)
    (hc : ∀ L₁ L₂ : Line K V, L₁ ≠ L₂ → (∃ p : ℙ K V, p ∈ L₁.coe ∧ p ∈ L₂.coe) → c L₁ ≠ c L₂) :
    let colorClass : α → Set (Projectivization.Subspace K V) :=
      fun a ↦ { L : Projectivization.Subspace K V | ∃ hL : IsLine L, c ⟨L, hL⟩ = a }
    IsLineParallelism (Set.range colorClass) ∧ Function.Injective colorClass := by
  intro colorClass
  have hpos : 0 < Module.finrank K V := by omega
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  have hbij_at : ∀ p : ℙ K V,
      Function.Bijective (fun L : { L : Line K V // p ∈ L.coe } ↦ c L.val) := by
    intro p
    let eL : { L : Projectivization.Subspace K V // IsLine L ∧ p ∈ L } ≃
        { L : Line K V // p ∈ L.coe } :=
      { toFun := fun ⟨L, hL, hpL⟩ ↦ ⟨⟨L, hL⟩, hpL⟩
        invFun := fun ⟨L, hpL⟩ ↦ ⟨L.coe, L.isLine', hpL⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcardL : Nat.card { L : Line K V // p ∈ L.coe } = Nat.card α := by
      rw [← Nat.card_congr eL, natCard_lines_through_point p hn, hα]
    have hinj : Function.Injective (fun L : { L : Line K V // p ∈ L.coe } ↦ c L.val) := by
      rintro ⟨L₁, hp₁⟩ ⟨L₂, hp₂⟩ hceq
      by_contra hne
      exact hc L₁ L₂ (fun h ↦ hne (Subtype.ext h)) ⟨p, hp₁, hp₂⟩ hceq
    have hfinL : Finite { L : Line K V // p ∈ L.coe } := by
      have : Finite V := Module.finite_of_finite K
      have : Finite (Projectivization.Subspace K V) :=
        Finite.of_injective Subspace.submodule Subspace.submodule.injective
      have : Finite (Line K V) := Finite.of_injective Line.coe (fun L₁ L₂ h ↦ by ext1; exact h)
      exact Subtype.finite
    cases nonempty_fintype α
    cases nonempty_fintype { L : Line K V // p ∈ L.coe }
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcardL
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcardL⟩
  have hspread : ∀ a : α, IsLineSpread (colorClass a) := by
    intro a
    refine ⟨fun L ⟨hL, _⟩ ↦ hL, fun p ↦ ?_⟩
    obtain ⟨⟨L, hpL⟩, hca, huniq⟩ := (hbij_at p).existsUnique a
    refine ⟨L.coe, ⟨⟨L.isLine', hca⟩, hpL⟩, ?_⟩
    rintro L' ⟨⟨hL', hca'⟩, hpL'⟩
    exact congrArg Line.coe (congrArg Subtype.val (huniq ⟨⟨L', hL'⟩, hpL'⟩ hca'))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro S ⟨a, rfl⟩
    exact hspread a
  · intro L hL
    refine ⟨colorClass (c ⟨L, hL⟩), ⟨⟨c ⟨L, hL⟩, rfl⟩, ⟨hL, rfl⟩⟩, ?_⟩
    rintro _ ⟨⟨a, rfl⟩, ⟨_, rfl⟩⟩
    rfl
  · intro a₁ a₂ ha
    obtain ⟨p⟩ := (inferInstance : Nonempty (ℙ K V))
    obtain ⟨L, ⟨⟨hL₁, hca₁⟩, _⟩, _⟩ := (hspread a₁).existsUnique_mem p
    obtain ⟨_, hca₂⟩ := (ha ▸ ⟨hL₁, hca₁⟩ : L ∈ colorClass a₂)
    exact hca₁.symm.trans hca₂

end LineParallelisms

section Collineations

/-- A *collineation* (`Projectivization.Collineation K V`) of `ℙ K V` is a bijection
`toEquiv : ℙ K V ≃ ℙ K V` such that both `toEquiv` and `toEquiv.symm` preserve projective
collinearity (`Projectivization.IsCollinear`). -/
@[ext]
structure Collineation (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] where
  /-- The underlying bijection on projective points. -/
  toEquiv : ℙ K V ≃ ℙ K V
  /-- Forward image preserves projective collinearity. -/
  isCollinear_image' : ∀ s : Set (ℙ K V), IsCollinear s → IsCollinear (toEquiv '' s)
  /-- Inverse image preserves projective collinearity. -/
  isCollinear_symm_image' :
    ∀ s : Set (ℙ K V), IsCollinear s → IsCollinear (toEquiv.symm '' s)

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

instance : EquivLike (Collineation K V) (ℙ K V) (ℙ K V) where
  coe f := f.toEquiv.toFun
  inv f := f.toEquiv.invFun
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' f g h₁ _ := by
    cases f
    cases g
    congr 1
    exact Equiv.coe_fn_injective h₁

variable (K V) in
/-- The identity collineation of `ℙ K V`. -/
@[expose]
def Collineation.id : Collineation K V where
  toEquiv := Equiv.refl _
  isCollinear_image' s hs := by simpa using hs
  isCollinear_symm_image' s hs := by simpa using hs

/-- The inverse of a collineation. -/
@[expose]
def Collineation.symm (f : Collineation K V) : Collineation K V where
  toEquiv := f.toEquiv.symm
  isCollinear_image' := f.isCollinear_symm_image'
  isCollinear_symm_image' := f.isCollinear_image'

/-- The composition `f ∘ g` of two collineations. -/
@[expose]
def Collineation.comp (f g : Collineation K V) : Collineation K V where
  toEquiv := g.toEquiv.trans f.toEquiv
  isCollinear_image' s hs := by
    rw [Equiv.coe_trans, Set.image_comp]
    exact f.isCollinear_image' _ (g.isCollinear_image' s hs)
  isCollinear_symm_image' s hs := by
    have hcomp : ((g.toEquiv.trans f.toEquiv).symm : ℙ K V → ℙ K V) =
        g.toEquiv.symm ∘ f.toEquiv.symm := rfl
    rw [hcomp, Set.image_comp]
    exact g.isCollinear_symm_image' _ (f.isCollinear_symm_image' s hs)

instance : Group (Collineation K V) where
  mul := Collineation.comp
  one := Collineation.id K V
  inv := Collineation.symm
  mul_assoc f g h := by
    ext p
    rfl
  one_mul f := by
    ext p
    rfl
  mul_one f := by
    ext p
    rfl
  inv_mul_cancel f := by
    ext p
    exact f.toEquiv.left_inv p

@[simp]
lemma Collineation.coe_toEquiv (f : Collineation K V) (p : ℙ K V) :
    f.toEquiv p = f p :=
  rfl

@[simp]
lemma Collineation.coe_one (p : ℙ K V) : (1 : Collineation K V) p = p :=
  rfl

@[simp]
lemma Collineation.coe_mul (f g : Collineation K V) (p : ℙ K V) :
    (f * g) p = f (g p) :=
  rfl

@[simp]
lemma Collineation.coe_inv (f : Collineation K V) (p : ℙ K V) :
    f⁻¹ p = f.symm p :=
  rfl

@[simp]
lemma Collineation.symm_one : (1 : Collineation K V).symm = 1 :=
  rfl

@[simp]
lemma Collineation.symm_mul (g f : Collineation K V) :
    (g * f).symm = f.symm * g.symm :=
  rfl

@[simp]
lemma Collineation.symm_apply_apply (f : Collineation K V) (p : ℙ K V) :
    f.symm (f p) = p :=
  f.toEquiv.left_inv p

@[simp]
lemma Collineation.apply_symm_apply (f : Collineation K V) (p : ℙ K V) :
    f (f.symm p) = p :=
  f.toEquiv.right_inv p

/-- A collineation preserves projective collinearity in both directions. -/
lemma Collineation.isCollinear_image_iff (f : Collineation K V) (s : Set (ℙ K V)) :
    IsCollinear (f '' s) ↔ IsCollinear s := by
  refine ⟨fun h ↦ ?_, f.isCollinear_image' s⟩
  have himg : f.symm '' (f '' s) = s := by
    ext p
    simp
  rw [← himg]
  exact f.isCollinear_symm_image' _ h

private lemma mem_joinLine_iff_isCollinear_of_ne {p q : ℙ K V} (hpq : p ≠ q) (r : ℙ K V) :
    r ∈ joinLine p q ↔ IsCollinear ({p, q, r} : Set (ℙ K V)) := by
  refine ⟨fun hr ↦ ⟨joinLine p q, inferInstance,
      (finrank_submodule_joinLine_eq_two_iff.mpr hpq).le, ?_⟩, fun hcol ↦ ?_⟩
  · rintro x (rfl | rfl | rfl)
    · exact mem_joinLine_left x q
    · exact mem_joinLine_right p x
    · exact hr
  · obtain ⟨_, _⟩ := (isCollinear_iff_span ({p, q, r} : Set (ℙ K V))).mp hcol
    have hle : (joinLine p q).submodule ≤ (Subspace.span ({p, q, r} : Set (ℙ K V))).submodule :=
      Subspace.submodule.monotone <| joinLine_le_iff.mpr
        ⟨Subspace.subset_span _ (by simp), Subspace.subset_span _ (by simp)⟩
    have hfin_eq : Module.finrank K (joinLine p q).submodule =
        Module.finrank K (Subspace.span ({p, q, r} : Set (ℙ K V))).submodule := by
      have hmono := Submodule.finrank_mono hle
      have h2 := finrank_submodule_joinLine_eq_two_iff.mpr hpq
      omega
    have heq : joinLine p q = Subspace.span ({p, q, r} : Set (ℙ K V)) :=
      Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq hle hfin_eq)
    rw [heq]
    exact Subspace.subset_span _ (by simp)

/-- Every `Projectivization.Collineation` satisfies `Projectivization.IsCollineation` on its
underlying equivalence. -/
theorem Collineation.isCollineation (f : Collineation K V) : IsCollineation f.toEquiv := by
  intro p q r
  rcases eq_or_ne p q with rfl | hpq
  · rw [mem_joinLine_self_iff, mem_joinLine_self_iff, f.toEquiv.injective.eq_iff]
  · have hfpq : f.toEquiv p ≠ f.toEquiv q := f.toEquiv.injective.ne hpq
    rw [mem_joinLine_iff_isCollinear_of_ne hpq, mem_joinLine_iff_isCollinear_of_ne hfpq]
    have himg : f '' ({p, q, r} : Set (ℙ K V)) = {f.toEquiv p, f.toEquiv q, f.toEquiv r} := by
      ext z
      simp
    rw [← himg, f.isCollinear_image_iff]

/-- Construct a `Projectivization.Collineation` from an equivalence satisfying
`Projectivization.IsCollineation`. -/
@[expose]
def Collineation.ofIsCollineation {T : ℙ K V ≃ ℙ K V} (hT : IsCollineation T) :
    Collineation K V where
  toEquiv := T
  isCollinear_image' s hs := (hT.isCollinear_image_iff s).mpr hs
  isCollinear_symm_image' s hs := (hT.symm.isCollinear_image_iff s).mpr hs

@[simp]
theorem Collineation.toEquiv_ofIsCollineation {T : ℙ K V ≃ ℙ K V} (hT : IsCollineation T) :
    (Collineation.ofIsCollineation hT).toEquiv = T :=
  rfl

/-- An equivalence `T : ℙ K V ≃ ℙ K V` satisfies `Projectivization.IsCollineation` if and only
if it is the underlying equivalence of a `Projectivization.Collineation`. -/
theorem isCollineation_iff_exists_collineation {T : ℙ K V ≃ ℙ K V} :
    IsCollineation T ↔ ∃ f : Collineation K V, f.toEquiv = T :=
  ⟨fun hT ↦ ⟨Collineation.ofIsCollineation hT, rfl⟩, fun ⟨f, hf⟩ ↦ hf ▸ f.isCollineation⟩

/-- Action of a collineation `f : Projectivization.Collineation K V` on projective subspaces
`Projectivization.Subspace K V`. -/
@[expose]
noncomputable def Collineation.mapSubspace (f : Collineation K V)
    (W : Projectivization.Subspace K V) : Projectivization.Subspace K V :=
  (Submodule.span K (Projectivization.rep '' (f '' (W : Set (ℙ K V))))).projectivization

/-- Definitional unfolding of `Projectivization.Collineation.mapSubspace`. -/
lemma Collineation.mapSubspace_def (f : Collineation K V) (W : Projectivization.Subspace K V) :
    f.mapSubspace W =
      (Submodule.span K (Projectivization.rep '' (f '' (W : Set (ℙ K V))))).projectivization :=
  rfl

/-- `Collineation.mapSubspace f` coincides with the complete-lattice isomorphism
`f.isCollineation.subspaceOrderIso`. -/
theorem Collineation.mapSubspace_eq_subspaceOrderIso (f : Collineation K V)
    (W : Projectivization.Subspace K V) :
    f.mapSubspace W = f.isCollineation.subspaceOrderIso W := by
  apply Subspace.submodule.injective
  rw [mapSubspace_def, Subspace.submodule.apply_symm_apply,
    ← Subspace.submodule_span_eq_span_rep]
  congr 1
  change Subspace.span (f.toEquiv '' (W : Set (ℙ K V))) = _
  rw [← f.isCollineation.subspaceOrderIso_span, Subspace.span_coe]

/-- A point `p` lies in `f.mapSubspace W` if and only if `f.symm p ∈ W`. -/
@[simp]
lemma Collineation.mem_mapSubspace_iff (f : Collineation K V)
    (W : Projectivization.Subspace K V) (p : ℙ K V) :
    p ∈ f.mapSubspace W ↔ f.symm p ∈ W := by
  rw [f.mapSubspace_eq_subspaceOrderIso W, f.isCollineation.mem_subspaceOrderIso_iff]
  rfl

/-- The underlying point set of `f.mapSubspace W` is `f '' (W : Set (ℙ K V))`. -/
@[simp]
lemma Collineation.mapSubspace_coe (f : Collineation K V)
    (W : Projectivization.Subspace K V) :
    (f.mapSubspace W : Set (ℙ K V)) = f '' (W : Set (ℙ K V)) := by
  rw [f.mapSubspace_eq_subspaceOrderIso W, f.isCollineation.coe_subspaceOrderIso_apply]
  rfl

@[simp]
lemma Collineation.mapSubspace_one (W : Projectivization.Subspace K V) :
    (1 : Collineation K V).mapSubspace W = W := by
  ext p
  simp

@[simp]
lemma Collineation.mapSubspace_mul (g f : Collineation K V)
    (W : Projectivization.Subspace K V) :
    (g * f).mapSubspace W = g.mapSubspace (f.mapSubspace W) := by
  ext p
  simp

@[simp]
lemma Collineation.mapSubspace_symm_mapSubspace (f : Collineation K V)
    (W : Projectivization.Subspace K V) :
    f.symm.mapSubspace (f.mapSubspace W) = W := by
  ext p
  simp

@[simp]
lemma Collineation.mapSubspace_mapSubspace_symm (f : Collineation K V)
    (W : Projectivization.Subspace K V) :
    f.mapSubspace (f.symm.mapSubspace W) = W := by
  ext p
  simp

/-- Monotonicity of `Collineation.mapSubspace` with respect to subspace inclusion. -/
lemma Collineation.mapSubspace_mono (f : Collineation K V)
    {W₁ W₂ : Projectivization.Subspace K V} (h : W₁ ≤ W₂) :
    f.mapSubspace W₁ ≤ f.mapSubspace W₂ := by
  intro p hp
  rw [mem_mapSubspace_iff] at hp ⊢
  exact h hp

/-- A collineation maps projective lines to projective lines. -/
lemma Collineation.isLine_mapSubspace (f : Collineation K V)
    {L : Projectivization.Subspace K V} (hL : IsLine L) :
    IsLine (f.mapSubspace L) := by
  have : Module.Finite K L.submodule := Module.finite_of_finrank_eq_succ hL
  rw [isLine_iff, f.mapSubspace_eq_subspaceOrderIso L,
    f.isCollineation.finrank_subspaceOrderIso L]
  exact hL

/-- Action of a collineation on `Projectivization.Line K V`. -/
@[expose]
noncomputable def Collineation.mapLine (f : Collineation K V) (L : Line K V) : Line K V :=
  ⟨f.mapSubspace L.coe, f.isLine_mapSubspace L.isLine'⟩

@[simp]
lemma Collineation.coe_mapLine (f : Collineation K V) (L : Line K V) :
    (f.mapLine L).coe = f.mapSubspace L.coe :=
  rfl

@[simp]
lemma Collineation.mem_mapLine_iff (f : Collineation K V) (L : Line K V) (p : ℙ K V) :
    p ∈ f.mapLine L ↔ f.symm p ∈ L :=
  f.mem_mapSubspace_iff L.coe p

/-- Collineations map line-spreads to line-spreads. -/
theorem Collineation.isLineSpread_mapSubspace (f : Collineation K V)
    {S : Set (Projectivization.Subspace K V)} (hS : IsLineSpread S) :
    IsLineSpread (f.mapSubspace '' S) := by
  refine ⟨?_, fun p ↦ ?_⟩
  · rintro _ ⟨L, hL, rfl⟩
    exact f.isLine_mapSubspace (hS.isLine hL)
  · obtain ⟨L, ⟨hLS, hpL⟩, huniq⟩ := hS.existsUnique_mem (f.symm p)
    refine ⟨f.mapSubspace L, ⟨⟨L, hLS, rfl⟩, (f.mem_mapSubspace_iff L p).mpr hpL⟩, ?_⟩
    rintro _ ⟨⟨L', hL'S, rfl⟩, hpL'⟩
    rw [f.mem_mapSubspace_iff] at hpL'
    rw [huniq L' ⟨hL'S, hpL'⟩]

/-- Collineations map line-parallelisms to line-parallelisms. -/
theorem Collineation.isLineParallelism_mapSubspace (f : Collineation K V)
    {P : Set (Set (Projectivization.Subspace K V))} (hP : IsLineParallelism P) :
    IsLineParallelism ((Set.image f.mapSubspace) '' P) := by
  refine ⟨?_, fun L hL ↦ ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact f.isLineSpread_mapSubspace (hP.isLineSpread hS)
  · have hL' : IsLine (f.symm.mapSubspace L) := f.symm.isLine_mapSubspace hL
    obtain ⟨S, ⟨hSP, hLS⟩, huniq⟩ := hP.existsUnique_mem hL'
    refine ⟨f.mapSubspace '' S, ⟨⟨S, hSP, rfl⟩, ⟨f.symm.mapSubspace L, hLS,
      f.mapSubspace_mapSubspace_symm L⟩⟩, ?_⟩
    rintro _ ⟨⟨S', hS'P, rfl⟩, ⟨L', hL'S', hLL'⟩⟩
    have hL'_eq : L' = f.symm.mapSubspace L := by
      rw [← hLL', f.mapSubspace_symm_mapSubspace]
    subst hL'_eq
    rw [huniq S' ⟨hS'P, hL'S'⟩]

/-- Two line-parallelisms `P₁` and `P₂` in `ℙ K V` are *equivalent*
(`Projectivization.AreEquivalentParallelisms`) if there exists a collineation
`f : Projectivization.Collineation K V` mapping `P₁` onto `P₂`. -/
@[expose]
def AreEquivalentParallelisms (P₁ P₂ : Set (Set (Projectivization.Subspace K V))) : Prop :=
  ∃ f : Collineation K V, (Set.image f.mapSubspace) '' P₁ = P₂

/-- Definitional unfolding of `Projectivization.AreEquivalentParallelisms`. -/
lemma areEquivalentParallelisms_def (P₁ P₂ : Set (Set (Projectivization.Subspace K V))) :
    AreEquivalentParallelisms P₁ P₂ =
      ∃ f : Collineation K V, (Set.image f.mapSubspace) '' P₁ = P₂ :=
  rfl

private lemma image_symm_image_mapSubspace (f : Collineation K V)
    (S : Set (Projectivization.Subspace K V)) :
    f.symm.mapSubspace '' (f.mapSubspace '' S) = S := by
  rw [Set.image_image]
  simp

private lemma image_mul_image_mapSubspace (g f : Collineation K V)
    (S : Set (Projectivization.Subspace K V)) :
    (g * f).mapSubspace '' S = g.mapSubspace '' (f.mapSubspace '' S) := by
  rw [Set.image_image]
  simp

/-- Reflexivity of `Projectivization.AreEquivalentParallelisms`. -/
lemma AreEquivalentParallelisms.refl (P : Set (Set (Projectivization.Subspace K V))) :
    AreEquivalentParallelisms P P :=
  ⟨1, by simp⟩

/-- Symmetry of `Projectivization.AreEquivalentParallelisms`. -/
lemma AreEquivalentParallelisms.symm {P₁ P₂ : Set (Set (Projectivization.Subspace K V))}
    (h : AreEquivalentParallelisms P₁ P₂) : AreEquivalentParallelisms P₂ P₁ := by
  obtain ⟨f, rfl⟩ := h
  refine ⟨f.symm, ?_⟩
  rw [Set.image_image]
  simp only [image_symm_image_mapSubspace, Set.image_id']

/-- Transitivity of `Projectivization.AreEquivalentParallelisms`. -/
lemma AreEquivalentParallelisms.trans {P₁ P₂ P₃ : Set (Set (Projectivization.Subspace K V))}
    (h₁₂ : AreEquivalentParallelisms P₁ P₂) (h₂₃ : AreEquivalentParallelisms P₂ P₃) :
    AreEquivalentParallelisms P₁ P₃ := by
  obtain ⟨f, rfl⟩ := h₁₂
  obtain ⟨g, rfl⟩ := h₂₃
  refine ⟨g * f, ?_⟩
  rw [Set.image_image]
  simp only [image_mul_image_mapSubspace]

/-- Equivalent line-parallelisms have the same cardinality. -/
lemma AreEquivalentParallelisms.natCard_eq {P₁ P₂ : Set (Set (Projectivization.Subspace K V))}
    (h : AreEquivalentParallelisms P₁ P₂) : Nat.card P₁ = Nat.card P₂ := by
  obtain ⟨f, rfl⟩ := h
  exact Nat.card_congr (Equiv.Set.image (Set.image f.mapSubspace) P₁
    (Set.image_injective.mpr (Function.LeftInverse.injective f.mapSubspace_symm_mapSubspace)))

/-- The canonical group homomorphism `(V ≃ₗ[K] V) →* Projectivization.Collineation K V`
sending a `K`-linear automorphism to its induced projective collineation. -/
@[expose]
def Collineation.ofLinearEquiv : (V ≃ₗ[K] V) →* Collineation K V where
  toFun e := Collineation.ofIsCollineation (IsCollineation.mapEquiv e)
  map_one' := by
    ext p
    induction p using Projectivization.ind with | h v hv =>
    rfl
  map_mul' e₁ e₂ := by
    ext p
    induction p using Projectivization.ind with | h v hv =>
    rfl

@[simp]
lemma Collineation.coe_ofLinearEquiv (e : V ≃ₗ[K] V) (p : ℙ K V) :
    Collineation.ofLinearEquiv e p = Projectivization.map e.toLinearMap e.injective p :=
  rfl

end Collineations

section BinaryFundamentalTheorem

local instance instFactPrimeTwoFTGP : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private lemma zmodTwo_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2), (by decide : ((2 : ℕ) : ZMod 2) = 0),
    zero_smul]

private lemma zmodTwo_add_ne_zero_of_ne {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {u v : M} (huv : u ≠ v) : u + v ≠ 0 := fun h ↦ huv <| by
  calc u = u + (u + v) := by rw [h, add_zero]
    _ = u + u + v := (add_assoc u u v).symm
    _ = v := by rw [zmodTwo_add_self u, zero_add]

private lemma zmodTwo_rep_add (f : Collineation (ZMod 2) V) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv_eq : u ≠ v) :
    (f (Projectivization.mk (ZMod 2) (u + v) (zmodTwo_add_ne_zero_of_ne huv_eq))).rep =
      (f (Projectivization.mk (ZMod 2) u hu)).rep +
        (f (Projectivization.mk (ZMod 2) v hv)).rep := by
  set huv : u + v ≠ 0 := zmodTwo_add_ne_zero_of_ne huv_eq
  set p := Projectivization.mk (ZMod 2) u hu
  set q := Projectivization.mk (ZMod 2) v hv
  set r := Projectivization.mk (ZMod 2) (u + v) huv
  have hpq : p ≠ q := mt (zmodTwo_mk_eq_mk_iff u v hu hv).mp huv_eq
  have hr_mem : r ∈ (lineOfPoints hpq).coe :=
    (zmodTwo_mem_lineOfPoints_iff hu hv huv hpq).mpr (Or.inr (Or.inr rfl))
  have hfpq : f p ≠ f q := f.toEquiv.injective.ne hpq
  have hfr_mem : f r ∈ (lineOfPoints hfpq).coe := by
    rw [lineOfPoints_coe_eq_joinLine hfpq]
    have hr_join : r ∈ joinLine p q := by rwa [← lineOfPoints_coe_eq_joinLine hpq]
    simpa using (f.isCollineation p q r).mp hr_join
  have hfp_eq : Projectivization.mk (ZMod 2) (f p).rep (f p).rep_ne_zero = f p := mk_rep (f p)
  have hfq_eq : Projectivization.mk (ZMod 2) (f q).rep (f q).rep_ne_zero = f q := mk_rep (f q)
  have hfr_eq : Projectivization.mk (ZMod 2) (f r).rep (f r).rep_ne_zero = f r := mk_rep (f r)
  have hfpq' : Projectivization.mk (ZMod 2) (f p).rep (f p).rep_ne_zero ≠
      Projectivization.mk (ZMod 2) (f q).rep (f q).rep_ne_zero := by
    rwa [hfp_eq, hfq_eq]
  have hmem' : Projectivization.mk (ZMod 2) (f r).rep (f r).rep_ne_zero ∈
      (lineOfPoints hfpq').coe := by
    have hline_eq : lineOfPoints hfpq' = lineOfPoints hfpq := by simp only [hfp_eq, hfq_eq]
    rw [hfr_eq, hline_eq]
    exact hfr_mem
  rcases (zmodTwo_mem_lineOfPoints_iff (f p).rep_ne_zero (f q).rep_ne_zero
      (f r).rep_ne_zero hfpq').mp hmem' with h1 | h2 | h3
  · exfalso
    apply hv
    have hrp : r = p := EquivLike.injective f (by
      rw [← hfr_eq, ← hfp_eq, zmodTwo_mk_eq_mk_iff]
      exact h1)
    have huv_u : u + v = u := (zmodTwo_mk_eq_mk_iff (u + v) u huv hu).mp hrp
    simpa using congrArg (· - u) huv_u
  · exfalso
    apply hu
    have hrq : r = q := EquivLike.injective f (by
      rw [← hfr_eq, ← hfq_eq, zmodTwo_mk_eq_mk_iff]
      exact h2)
    have huv_v : u + v = v := (zmodTwo_mk_eq_mk_iff (u + v) v huv hv).mp hrq
    simpa using congrArg (· - v) huv_v
  · exact h3

/-- **Fundamental Theorem of Projective Geometry over $\mathbb{F}_2$**: for any
`ZMod 2`-module `V`, every collineation of `ℙ (ZMod 2) V` is induced by a unique `ZMod 2`-linear
automorphism of `V`, giving a group isomorphism
`Projectivization.Collineation (ZMod 2) V ≃* (V ≃ₗ[ZMod 2] V)`. -/
@[expose]
noncomputable def Collineation.linearEquivZModTwo :
    Collineation (ZMod 2) V ≃* (V ≃ₗ[ZMod 2] V) := by
  classical
  -- Step 1: Canonical representative lift `fn f : V → V` of a collineation `f`.
  let fn : Collineation (ZMod 2) V → V → V := fun f v ↦
    if hv : v = 0 then 0 else (f (Projectivization.mk (ZMod 2) v hv)).rep
  have hfn_zero : ∀ f : Collineation (ZMod 2) V, fn f 0 = 0 := fun _ ↦ dite_eq_left rfl
  have hfn_ne : ∀ (f : Collineation (ZMod 2) V) {v : V} (hv : v ≠ 0),
      fn f v = (f (Projectivization.mk (ZMod 2) v hv)).rep := fun _ _ hv ↦ dite_eq_right hv
  have hfn_inv : ∀ (f g : Collineation (ZMod 2) V),
      (∀ p : ℙ (ZMod 2) V, g (f p) = p) → ∀ v : V, fn g (fn f v) = v := by
    intro f g hgf v
    by_cases hv : v = 0
    · subst hv
      rw [hfn_zero f, hfn_zero g]
    · rw [hfn_ne f hv]
      set w := (f (Projectivization.mk (ZMod 2) v hv)).rep
      have hw : w ≠ 0 := (f (Projectivization.mk (ZMod 2) v hv)).rep_ne_zero
      rw [hfn_ne g hw, mk_rep _, hgf, zmodTwo_mk_rep]
  -- Step 2: Upgrade `fn f` to a `ZMod 2`-linear automorphism `toEqv f : V ≃ₗ[ZMod 2] V`.
  let toLin : Collineation (ZMod 2) V → (V →ₗ[ZMod 2] V) := fun f ↦
    { toFun := fn f
      map_add' := fun u v ↦ by
        by_cases hu : u = 0
        · subst hu
          rw [zero_add, hfn_zero, zero_add]
        · by_cases hv : v = 0
          · subst hv
            rw [add_zero, hfn_zero, add_zero]
          · by_cases huv_eq : u = v
            · subst huv_eq
              rw [zmodTwo_add_self u, hfn_zero, hfn_ne f hu, zmodTwo_add_self]
            · rw [hfn_ne f (zmodTwo_add_ne_zero_of_ne huv_eq), hfn_ne f hu, hfn_ne f hv]
              exact zmodTwo_rep_add f hu hv huv_eq
      map_smul' := fun c v ↦ by
        have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases hc c with rfl | rfl
        · simp [hfn_zero]
        · simp }
  let toEqv : Collineation (ZMod 2) V → (V ≃ₗ[ZMod 2] V) := fun f ↦
    { toLinearMap := toLin f
      invFun := fn f.symm
      left_inv := hfn_inv f f.symm f.symm_apply_apply
      right_inv := hfn_inv f.symm f f.apply_symm_apply }
  -- Step 3: Package `toEqv` and `Collineation.ofLinearEquiv` as a group isomorphism.
  exact
    { toFun := toEqv
      invFun := Collineation.ofLinearEquiv
      left_inv := fun f ↦ by
        ext p
        induction p using Projectivization.ind with | h v hv =>
        change Collineation.ofLinearEquiv (toEqv f)
          (Projectivization.mk (ZMod 2) v hv) = f (Projectivization.mk (ZMod 2) v hv)
        rw [Collineation.coe_ofLinearEquiv, map_mk]
        have hfv : (toEqv f : V →ₗ[ZMod 2] V) v =
            (f (Projectivization.mk (ZMod 2) v hv)).rep :=
          hfn_ne f hv
        simp_rw [hfv]
        exact mk_rep (f (Projectivization.mk (ZMod 2) v hv))
      right_inv := fun e ↦ by
        ext v
        by_cases hv : v = 0
        · subst hv
          change fn (Collineation.ofLinearEquiv e) 0 = e 0
          rw [hfn_zero, map_zero]
        · change fn (Collineation.ofLinearEquiv e) v = e v
          rw [hfn_ne _ hv, Collineation.coe_ofLinearEquiv, map_mk, zmodTwo_mk_rep]
          rfl
      map_mul' := fun f g ↦ by
        ext v
        by_cases hv : v = 0
        · subst hv
          change fn (f * g) 0 = fn f (fn g 0)
          rw [hfn_zero, hfn_zero, hfn_zero]
        · change fn (f * g) v = fn f (fn g v)
          rw [hfn_ne (f * g) hv, hfn_ne g hv]
          set p := Projectivization.mk (ZMod 2) v hv
          set w := (g p).rep
          have hw : w ≠ 0 := (g p).rep_ne_zero
          rw [hfn_ne f hw, mk_rep (g p)]
          rfl }

@[simp]
lemma Collineation.linearEquivZModTwo_apply_of_ne (f : Collineation (ZMod 2) V)
    {v : V} (hv : v ≠ 0) :
    Collineation.linearEquivZModTwo f v =
      (f (Projectivization.mk (ZMod 2) v hv)).rep := by
  classical
  change (if hv' : v = 0 then 0 else _) = _
  exact dite_eq_right hv

@[simp]
lemma Collineation.linearEquivZModTwo_symm_apply (e : V ≃ₗ[ZMod 2] V) (p : ℙ (ZMod 2) V) :
    Collineation.linearEquivZModTwo.symm e p =
      Projectivization.map e.toLinearMap e.injective p :=
  rfl

end BinaryFundamentalTheorem

end Projectivization
