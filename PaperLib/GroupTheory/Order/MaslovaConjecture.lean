module

public import PaperLib.GroupTheory.Order.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.GroupTheory.Solvable

import Mathlib.GroupTheory.Nilpotent

/-!
# Maslova's Conjecture on Gruenberg–Kegel Prime Graphs

This module defines **Maslova's Conjecture** (`Group.MaslovaConjecture`) on Gruenberg–Kegel prime
graphs of finite groups without $3$-cocliques (Problem 19.36 of the Kourovka Notebook; see
E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
Notebook*, 19th ed., Novosibirsk, 2018; I. B. Gorshkov and N. V. Maslova, *Algebra and Logic* 57
(2018), no. 2, 115–129), proves its universe-level invariance across all type universes, and
records unconditional special cases (solvable and nilpotent finite groups) together with concrete
witnesses on $\mathrm{Sym}(3)$ and $\mathbb{Z}/6\mathbb{Z}$.

## Main declarations

- `Group.MaslovaConjecture`: the open conjecture stating that for every finite group $G$ whose
  Gruenberg–Kegel prime graph $\Gamma(G)$ has no $3$-coclique
  (`(Monoid.primeGraph G)ᶜ.CliqueFree 3`), there exists a finite solvable group $S$ whose prime
  graph is isomorphic to $\Gamma(G)$.
- `Group.maslovaConjecture_def`, `Group.maslovaConjecture_iff`: unfolding and logical equivalence
  lemmas for `Group.MaslovaConjecture`.
- `Group.maslovaConjecture_iff_universe`: universe invariance showing `MaslovaConjecture.{u}` is
  equivalent to `MaslovaConjecture.{v}` for arbitrary universes `u, v`.
- `Group.exists_solvable_primeGraph_iso_of_isSolvable`,
  `Group.exists_solvable_primeGraph_iso_of_isNilpotent`: unconditional satisfaction of the
  conclusion of Maslova's Conjecture for finite solvable and finite nilpotent groups.
- `Group.cliqueFree_three_compl_primeGraph_perm_fin_three`,
  `Group.cliqueFree_three_compl_primeGraph_multiplicative_zmod_six`: concrete finite group
  witnesses satisfying the hypothesis and conclusion of Maslova's Conjecture.

## References

* Chris Florez, Jonathan Higgins, Kyle Huang, Thomas Michael Keller, Dawei Shen, *Minimal Prime
  Graphs of Finite Solvable Groups*, arXiv:2011.10403 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace Group

universe u v

/-- **Maslova's Conjecture** (Kourovka Notebook, Problem 19.36; Gorshkov–Maslova, *Algebra and
Logic* 57 (2018), 115–129): if $G$ is a finite group whose Gruenberg–Kegel prime graph $\Gamma(G)$
contains no $3$-coclique (equivalently, $\overline{\Gamma(G)}$ is triangle-free), then $\Gamma(G)$
is isomorphic to the Gruenberg–Kegel prime graph $\Gamma(S)$ of some finite solvable group $S$. -/
def MaslovaConjecture : Prop :=
  ∀ (G : Type u) [Group G] [Finite G],
    (Monoid.primeGraph G)ᶜ.CliqueFree 3 →
      ∃ (S : Type u) (_ : Group S) (_ : Finite S) (_ : Group.IsSolvable S),
        Nonempty (Monoid.primeGraph G ≃g Monoid.primeGraph S)

/-- Definitional unfolding of `Group.MaslovaConjecture`. -/
theorem maslovaConjecture_def :
    MaslovaConjecture.{u} =
      (∀ (G : Type u) [Group G] [Finite G],
        (Monoid.primeGraph G)ᶜ.CliqueFree 3 →
          ∃ (S : Type u) (_ : Group S) (_ : Finite S) (_ : Group.IsSolvable S),
            Nonempty (Monoid.primeGraph G ≃g Monoid.primeGraph S)) := by
  rfl

/-- Logical characterization of `Group.MaslovaConjecture`. -/
theorem maslovaConjecture_iff :
    MaslovaConjecture.{u} ↔
      ∀ (G : Type u) [Group G] [Finite G],
        (Monoid.primeGraph G)ᶜ.CliqueFree 3 →
          ∃ (S : Type u) (_ : Group S) (_ : Finite S) (_ : Group.IsSolvable S),
            Nonempty (Monoid.primeGraph G ≃g Monoid.primeGraph S) := by
  rfl

private def isoComplAux {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := fun {a b} ↦ by
    simp [SimpleGraph.compl_adj, e.map_rel_iff, e.injective.eq_iff]

private lemma cliqueFree_compl_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {n : ℕ} (h : Gᶜ.CliqueFree n) : Hᶜ.CliqueFree n := by
  intro s hs
  let e' : Hᶜ ≃g Gᶜ := isoComplAux e.symm
  have hs' : Gᶜ.IsNClique n (s.map e'.toEquiv.toEmbedding) := by
    refine ⟨?_, by simp [hs.card_eq]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact e'.map_rel_iff.mpr (hs.isClique ha hb (fun hab ↦ hxy (congrArg e' hab)))
  exact h _ hs'

private structure LiftCarrier (n : ℕ) : Type v where
  val : Fin n

private lemma transfer_finite_group_to_universe {G : Type u} [Group G] [Finite G] :
    ∃ (H : Type v) (_ : Group H) (_ : Finite H), Nonempty (G ≃* H) := by
  classical
  let e0 : G ≃ Fin (Nat.card G) := Finite.equivFinOfCardEq rfl
  let e1 : G ≃ LiftCarrier.{v} (Nat.card G) :=
    e0.trans ⟨LiftCarrier.mk, LiftCarrier.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let instG : Group (LiftCarrier.{v} (Nat.card G)) :=
    { mul := fun x y ↦ e1 (e1.symm x * e1.symm y)
      one := e1 1
      inv := fun x ↦ e1 (e1.symm x)⁻¹
      mul_assoc := fun a b c ↦ by
        change e1 (e1.symm (e1 (e1.symm a * e1.symm b)) * e1.symm c) =
          e1 (e1.symm a * e1.symm (e1 (e1.symm b * e1.symm c)))
        simp [mul_assoc]
      one_mul := fun a ↦ by
        change e1 (e1.symm (e1 1) * e1.symm a) = a
        simp
      mul_one := fun a ↦ by
        change e1 (e1.symm a * e1.symm (e1 1)) = a
        simp
      inv_mul_cancel := fun a ↦ by
        change e1 (e1.symm (e1 (e1.symm a)⁻¹) * e1.symm a) = e1 1
        simp }
  have instF : Finite (LiftCarrier.{v} (Nat.card G)) := Equiv.finite_iff e1 |>.mp inferInstance
  let φ : G ≃* LiftCarrier.{v} (Nat.card G) :=
    { toEquiv := e1
      map_mul' := fun x y ↦ by
        change e1 (x * y) = e1 (e1.symm (e1 x) * e1.symm (e1 y))
        simp }
  exact ⟨LiftCarrier.{v} (Nat.card G), instG, instF, ⟨φ⟩⟩

private lemma maslovaConjecture_mp : MaslovaConjecture.{u} → MaslovaConjecture.{v} := by
  intro h G _ _ hcf
  obtain ⟨G', instG', instF', ⟨eG⟩⟩ := transfer_finite_group_to_universe.{v, u} (G := G)
  have hcf' : (Monoid.primeGraph G')ᶜ.CliqueFree 3 :=
    cliqueFree_compl_of_iso eG.primeGraphIso hcf
  obtain ⟨S', instS', instFS', instSolv', ⟨eGS'⟩⟩ := h G' hcf'
  obtain ⟨S, instS, instFS, ⟨eS⟩⟩ := transfer_finite_group_to_universe.{u, v} (G := S')
  have instSolv : Group.IsSolvable S :=
    Group.isSolvable_of_surjective (f := eS.toMonoidHom) eS.surjective
  exact ⟨S, instS, instFS, instSolv,
    ⟨eG.primeGraphIso.trans (eGS'.trans eS.primeGraphIso)⟩⟩

/-- **Universe invariance of Maslova's Conjecture**: `Group.MaslovaConjecture.{u}` is logically
equivalent across all type universes `u` and `v`. -/
theorem maslovaConjecture_iff_universe :
    MaslovaConjecture.{u} ↔ MaslovaConjecture.{v} :=
  ⟨maslovaConjecture_mp.{u, v}, maslovaConjecture_mp.{v, u}⟩

/-- Every finite solvable group trivially satisfies the conclusion of Maslova's Conjecture with
itself as witness. -/
theorem exists_solvable_primeGraph_iso_of_isSolvable (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G] :
    ∃ (S : Type u) (_ : Group S) (_ : Finite S) (_ : Group.IsSolvable S),
      Nonempty (Monoid.primeGraph G ≃g Monoid.primeGraph S) :=
  ⟨G, inferInstance, inferInstance, inferInstance, ⟨SimpleGraph.Iso.refl⟩⟩

/-- Every finite nilpotent group satisfies the conclusion of Maslova's Conjecture. -/
theorem exists_solvable_primeGraph_iso_of_isNilpotent (G : Type u) [Group G] [Finite G]
    [Group.IsNilpotent G] :
    ∃ (S : Type u) (_ : Group S) (_ : Finite S) (_ : Group.IsSolvable S),
      Nonempty (Monoid.primeGraph G ≃g Monoid.primeGraph S) :=
  exists_solvable_primeGraph_iso_of_isSolvable G

/-- Concrete witness: the prime graph of $\mathrm{Sym}(3)$ has no $3$-coclique (since its prime
spectrum has cardinality $2$), and $\mathrm{Sym}(3)$ is solvable. -/
theorem cliqueFree_three_compl_primeGraph_perm_fin_three :
    (Monoid.primeGraph (Equiv.Perm (Fin 3)))ᶜ.CliqueFree 3 := by
  intro s hs
  have hsub : s.image (fun x : Monoid.primeSpectrum (Equiv.Perm (Fin 3)) ↦ (x : ℕ)) ⊆ {2, 3} := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    have hx : (x : ℕ) ∈ ({2, 3} : Set ℕ) := primeSpectrum_perm_fin_three ▸ x.property
    simpa using hx
  have hcard :
      (s.image (fun x : Monoid.primeSpectrum (Equiv.Perm (Fin 3)) ↦ (x : ℕ))).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (by decide)
  rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.card_eq] at hcard
  omega

/-- Concrete witness: the prime graph of $\mathbb{Z}/6\mathbb{Z}$ (`Multiplicative (ZMod 6)`) has
edgeless complement, hence contains no $3$-coclique. -/
theorem cliqueFree_three_compl_primeGraph_multiplicative_zmod_six :
    (Monoid.primeGraph (Multiplicative (ZMod 6)))ᶜ.CliqueFree 3 := by
  rw [primeGraph_multiplicative_zmod_six_eq_top, compl_top]
  intro s hs
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [hs.card_eq]; omega)
  exact hs.isClique hu hv huv

end Group
