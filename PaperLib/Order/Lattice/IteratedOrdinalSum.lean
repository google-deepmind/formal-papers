module

public import PaperLib.Order.Lattice.ConvexCongruence
public import Mathlib.Order.Fin.Tuple

/-!
# Iterated Glued Ordinal Sums and the Prime–Coatom Congruence Lattice Class

This module constructs finite $(n + 1)$-ary iterated glued ordinal sums
$L_0 \oplus L_1 \oplus \dots \oplus L_n$ (`OrdinalSum.Iterated`) of `Fin`-indexed families of
bounded lattices, establishes their functorial bounded lattice homomorphisms, congruence lattice
order isomorphism $\prod_{i = 0}^n \mathrm{Con}(L_i) \simeq_o \mathrm{Con}(\bigoplus_{i = 0}^n L_i)$
(`OrdinalSum.iteratedConOrderIso`), pullback and kernel formulas, and prime congruence criterion,
and studies the class of lattices whose prime congruences coincide with coatoms of `LatticeCon L`
(`LatticeCon.HasPrimeIffCoatom`), including closure under products and ordinal sums and the
five-element pentagon counterexample `PentagonN5`. It also re-exports
`PaperLib.Order.Lattice.ConvexCongruence`.

## Main declarations

- `OrdinalSum.Iterated`, `OrdinalSum.instLatticeIterated`, `OrdinalSum.instBoundedOrderIterated`,
  `OrdinalSum.iteratedMap`: finite $(n + 1)$-ary iterated glued ordinal sum of bounded lattices and
  functorial action on bounded lattice homomorphisms.
- `OrdinalSum.iteratedConOrderIso`, `OrdinalSum.iteratedCon`, `OrdinalSum.comap_iteratedMap`,
  `OrdinalSum.ker_iteratedMap`, `OrdinalSum.isPrime_iteratedCon_iff`: congruence decomposition
  $\prod_{i = 0}^n \mathrm{Con}(L_i) \simeq_o \mathrm{Con}(\bigoplus_{i = 0}^n L_i)$, congruence
  pullback and kernel identities, and prime congruence characterization.
- `Prod.isCoatom_iff`, `Pi.isCoatom_iff`, `LatticeCon.HasPrimeIffCoatom`,
  `LatticeCon.HasPrimeIffCoatom.of_complemented_con`, `LatticeCon.HasPrimeIffCoatom.of_distrib`,
  `LatticeCon.HasPrimeIffCoatom.of_finite_modular`,
  `LatticeCon.HasPrimeIffCoatom.of_isRelativelyComplemented`, `LatticeCon.HasPrimeIffCoatom.prod`,
  `LatticeCon.HasPrimeIffCoatom.finPi`, `LatticeCon.HasPrimeIffCoatom.ordinalSum`,
  `LatticeCon.HasPrimeIffCoatom.iteratedOrdinalSum`: coatom characterizations in products, base
  classes satisfying $\mathrm{Spec}_{\mathrm{Con}}(L) = \mathrm{Max}(\mathrm{Con}(L))$, and closure
  properties.
- `PentagonN5`, `PentagonN5.not_hasPrimeIffCoatom`, `LatticeCon.exists_hasPrimeIffCoatom`,
  `LatticeCon.exists_not_hasPrimeIffCoatom`: the five-element non-modular pentagon lattice
  $\mathcal{N}_5$ and nontrivial witnesses for `LatticeCon.HasPrimeIffCoatom`.

## References

* Adriana Balan, Alexander Kurz, *An equational approach to enriched distributivity*,
  arXiv:2112.13290 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section IteratedOrdinalSums

namespace OrdinalSum

/- Explicit universe variables `u, v` allow the recursive `PSigma` step to bundle a carrier
`Type u` together with its `Lattice` and `BoundedOrder` instances across `Fin (n + 1) → Type u`
without universe-bumping `Iterated n L : Type u`. -/
universe u v

/-- Finite $(n + 1)$-ary iterated glued ordinal sum $L_0 \oplus L_1 \oplus \dots \oplus L_n$ of a
`Fin`-indexed family of bounded lattices. -/
def Iterated (n : ℕ) (L : Fin (n + 1) → Type u)
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] : Type u :=
  (Nat.rec (motive := fun k ↦ ∀ (L : Fin (k + 1) → Type u)
      [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)],
      Σ' (C : Type u) (hL : Lattice C),
        @BoundedOrder C hL.toSemilatticeInf.toPartialOrder.toLE)
    (fun L hL hB ↦ ⟨L 0, hL 0, hB 0⟩)
    (fun k ih L hL hB ↦
      let prev := @ih (fun i ↦ L i.castSucc) (fun i ↦ hL i.castSucc) (fun i ↦ hB i.castSucc)
      ⟨@OrdinalSum prev.1 (L (Fin.last (k + 1)))
        prev.2.1.toSemilatticeInf.toPartialOrder prev.2.2.toOrderTop _ _,
       @OrdinalSum.instLattice prev.1 (L (Fin.last (k + 1))) prev.2.1 _ prev.2.2.toOrderTop _,
       @OrdinalSum.instBoundedOrder prev.1 (L (Fin.last (k + 1)))
        prev.2.1.toSemilatticeInf.toPartialOrder prev.2.2.toOrderTop _ _ prev.2.2.toOrderBot _⟩)
    n L).1

/-- `Lattice` instance on `OrdinalSum.Iterated`. -/
instance instLatticeIterated (n : ℕ) (L : Fin (n + 1) → Type u)
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] : Lattice (Iterated n L) :=
  (Nat.rec (motive := fun k ↦ ∀ (L : Fin (k + 1) → Type u)
      [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)],
      Σ' (C : Type u) (hL : Lattice C),
        @BoundedOrder C hL.toSemilatticeInf.toPartialOrder.toLE)
    (fun L hL hB ↦ ⟨L 0, hL 0, hB 0⟩)
    (fun k ih L hL hB ↦
      let prev := @ih (fun i ↦ L i.castSucc) (fun i ↦ hL i.castSucc) (fun i ↦ hB i.castSucc)
      ⟨@OrdinalSum prev.1 (L (Fin.last (k + 1)))
        prev.2.1.toSemilatticeInf.toPartialOrder prev.2.2.toOrderTop _ _,
       @OrdinalSum.instLattice prev.1 (L (Fin.last (k + 1))) prev.2.1 _ prev.2.2.toOrderTop _,
       @OrdinalSum.instBoundedOrder prev.1 (L (Fin.last (k + 1)))
        prev.2.1.toSemilatticeInf.toPartialOrder prev.2.2.toOrderTop _ _ prev.2.2.toOrderBot _⟩)
    n L).2.1

/-- `BoundedOrder` instance on `OrdinalSum.Iterated`. -/
instance instBoundedOrderIterated (n : ℕ) (L : Fin (n + 1) → Type u)
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] : BoundedOrder (Iterated n L) :=
  (Nat.rec (motive := fun k ↦ ∀ (L : Fin (k + 1) → Type u)
      [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)],
      Σ' (C : Type u) (hL : Lattice C),
        @BoundedOrder C hL.toSemilatticeInf.toPartialOrder.toLE)
    (fun L hL hB ↦ ⟨L 0, hL 0, hB 0⟩)
    (fun k ih L hL hB ↦
      let prev := @ih (fun i ↦ L i.castSucc) (fun i ↦ hL i.castSucc) (fun i ↦ hB i.castSucc)
      ⟨@OrdinalSum prev.1 (L (Fin.last (k + 1)))
        prev.2.1.toSemilatticeInf.toPartialOrder prev.2.2.toOrderTop _ _,
       @OrdinalSum.instLattice prev.1 (L (Fin.last (k + 1))) prev.2.1 _ prev.2.2.toOrderTop _,
       @OrdinalSum.instBoundedOrder prev.1 (L (Fin.last (k + 1)))
        prev.2.1.toSemilatticeInf.toPartialOrder prev.2.2.toOrderTop _ _ prev.2.2.toOrderBot _⟩)
    n L).2.2

/-- Base case `n = 0` of `OrdinalSum.Iterated`. -/
lemma iterated_zero (L : Fin 1 → Type u) [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] :
    Iterated 0 L = L 0 := rfl

/-- Successor step of `OrdinalSum.Iterated` as a binary `OrdinalSum`. -/
lemma iterated_succ (n : ℕ) (L : Fin (n + 2) → Type u)
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] :
    Iterated (n + 1) L = @OrdinalSum (Iterated n (fun i ↦ L i.castSucc)) (L (Fin.last (n + 1)))
      (instLatticeIterated n _).toSemilatticeInf.toPartialOrder
      (instBoundedOrderIterated n _).toOrderTop _ _ := rfl

/-- Functorial action of `OrdinalSum.Iterated` on a `Fin`-indexed tuple of `BoundedLatticeHom`
maps. -/
def iteratedMap : ∀ (n : ℕ) {L : Fin (n + 1) → Type u} {M : Fin (n + 1) → Type v}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
    [∀ i, Lattice (M i)] [∀ i, BoundedOrder (M i)],
    (∀ i, BoundedLatticeHom (L i) (M i)) → BoundedLatticeHom (Iterated n L) (Iterated n M)
  | 0, _, _, _, _, _, _, f => f 0
  | m + 1, L, M, _, _, _, _, f =>
    @mapBoundedLatticeHom (Iterated m (fun i ↦ L i.castSucc)) (L (Fin.last (m + 1)))
      (Iterated m (fun i ↦ M i.castSucc)) (M (Fin.last (m + 1)))
      (instLatticeIterated m _) (instBoundedOrderIterated m _) _ _
      (instLatticeIterated m _) (instBoundedOrderIterated m _) _ _
      (iteratedMap m (fun i ↦ f i.castSucc)) (f (Fin.last (m + 1)))

/-- Base case `n = 0` of `OrdinalSum.iteratedMap`. -/
@[simp, grind =]
lemma iteratedMap_zero {L : Fin 1 → Type u} {M : Fin 1 → Type v}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
    [∀ i, Lattice (M i)] [∀ i, BoundedOrder (M i)]
    (f : ∀ i, BoundedLatticeHom (L i) (M i)) :
    iteratedMap 0 f = f 0 := rfl

/-- Successor step of `OrdinalSum.iteratedMap` via `OrdinalSum.mapBoundedLatticeHom`. -/
@[simp, grind =]
lemma iteratedMap_succ {n : ℕ} {L : Fin (n + 2) → Type u} {M : Fin (n + 2) → Type v}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
    [∀ i, Lattice (M i)] [∀ i, BoundedOrder (M i)]
    (f : ∀ i, BoundedLatticeHom (L i) (M i)) :
    iteratedMap (n + 1) f =
      @mapBoundedLatticeHom (Iterated n (fun i ↦ L i.castSucc)) (L (Fin.last (n + 1)))
        (Iterated n (fun i ↦ M i.castSucc)) (M (Fin.last (n + 1)))
        (instLatticeIterated n _) (instBoundedOrderIterated n _) _ _
        (instLatticeIterated n _) (instBoundedOrderIterated n _) _ _
        (iteratedMap n (fun i ↦ f i.castSucc)) (f (Fin.last (n + 1))) := rfl

/-- Canonical order isomorphism decomposing `LatticeCon` of `OrdinalSum.Iterated` into
`Fin`-indexed tuples of component congruences. -/
def iteratedConOrderIso : ∀ (n : ℕ) (L : Fin (n + 1) → Type u)
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)],
    (∀ i : Fin (n + 1), LatticeCon (L i)) ≃o LatticeCon (Iterated n L)
  | 0, _, _, _ =>
    { toFun := fun c ↦ c 0
      invFun := fun θ i ↦ Fin.cases θ (fun j ↦ Fin.elim0 j) i
      left_inv := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
      right_inv := fun _ ↦ rfl
      map_rel_iff' := ⟨fun h i ↦ Fin.cases h (fun j ↦ Fin.elim0 j) i, fun h ↦ h 0⟩ }
  | m + 1, L, _, _ =>
    let e₁ := iteratedConOrderIso m (fun i ↦ L i.castSucc)
    (Fin.snocOrderIso (fun i ↦ LatticeCon (L i))).symm.trans <|
      OrderIso.prodComm.trans <|
        (RelIso.mk (e₁.toEquiv.prodCongr (Equiv.refl _))
          (and_congr e₁.map_rel_iff Iff.rfl)).trans <|
          @conOrderIso (Iterated m (fun i ↦ L i.castSucc)) (L (Fin.last (m + 1)))
            (instLatticeIterated m _) _ (instBoundedOrderIterated m _).toOrderTop _

/-- Assembled congruence $\bigoplus_i \beta_i$ on `OrdinalSum.Iterated` from a tuple of component
congruences. -/
def iteratedCon {n : ℕ} {L : Fin (n + 1) → Type u}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
    (β : ∀ i, LatticeCon (L i)) : LatticeCon (Iterated n L) :=
  iteratedConOrderIso n L β

/-- Definitional equation expressing `OrdinalSum.iteratedCon` via
`OrdinalSum.iteratedConOrderIso`. -/
lemma iteratedCon_def {n : ℕ} {L : Fin (n + 1) → Type u}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] (β : ∀ i, LatticeCon (L i)) :
    iteratedCon β = iteratedConOrderIso n L β := rfl

/-- The underlying function of `OrdinalSum.iteratedConOrderIso` is `OrdinalSum.iteratedCon`. -/
lemma iteratedConOrderIso_def (n : ℕ) (L : Fin (n + 1) → Type u)
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] :
    (iteratedConOrderIso n L : (∀ i : Fin (n + 1), LatticeCon (L i)) → LatticeCon (Iterated n L)) =
      iteratedCon := rfl

/-- Forward evaluation of `OrdinalSum.iteratedConOrderIso` as `OrdinalSum.iteratedCon`. -/
@[simp, grind =]
lemma iteratedConOrderIso_apply {n : ℕ} {L : Fin (n + 1) → Type u}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] (β : ∀ i, LatticeCon (L i)) :
    iteratedConOrderIso n L β = iteratedCon β :=
  congrFun (iteratedConOrderIso_def n L) β

/-- Inverse of `OrdinalSum.iteratedConOrderIso` on `OrdinalSum.iteratedCon`. -/
@[simp, grind =]
lemma iteratedConOrderIso_symm_apply_iteratedCon {n : ℕ} {L : Fin (n + 1) → Type u}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] (β : ∀ i, LatticeCon (L i)) :
    (iteratedConOrderIso n L).symm (iteratedCon β) = β :=
  (iteratedConOrderIso n L).symm_apply_apply β

/-- Base case `n = 0` of the inverse of `OrdinalSum.iteratedConOrderIso`. -/
@[simp, grind =]
lemma iteratedConOrderIso_zero_symm_apply {L : Fin 1 → Type u}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] (θ : LatticeCon (Iterated 0 L)) :
    (iteratedConOrderIso 0 L).symm θ 0 = θ := rfl

/-- Base case `n = 0` of `OrdinalSum.iteratedCon`. -/
@[simp, grind =]
theorem iteratedCon_zero {L : Fin 1 → Type u} [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
    (β : ∀ i, LatticeCon (L i)) : iteratedCon β = β 0 := rfl

/-- Successor step of `OrdinalSum.iteratedCon` as a binary `OrdinalSum.conSum`. -/
theorem iteratedCon_succ {n : ℕ} {L : Fin (n + 2) → Type u}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] (β : ∀ i, LatticeCon (L i)) :
    iteratedCon β = @conSum (Iterated n (fun i ↦ L i.castSucc)) (L (Fin.last (n + 1)))
      (instLatticeIterated n _) _ (instBoundedOrderIterated n _).toOrderTop _
      (iteratedCon (fun i ↦ β i.castSucc)) (β (Fin.last (n + 1))) := rfl

private lemma iteratedConOrderIso_succ_symm {n : ℕ} {L : Fin (n + 2) → Type u}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] (θ : LatticeCon (Iterated (n + 1) L)) :
    (iteratedConOrderIso (n + 1) L).symm θ =
      Fin.snoc (α := fun i ↦ LatticeCon (L i))
        ((iteratedConOrderIso n (fun j ↦ L j.castSucc)).symm
          (@restrictConLeft (Iterated n (fun j ↦ L j.castSucc)) (L (Fin.last (n + 1)))
            (instLatticeIterated n _) _ (instBoundedOrderIterated n _).toOrderTop _ θ))
        (@restrictConRight (Iterated n (fun j ↦ L j.castSucc)) (L (Fin.last (n + 1)))
          (instLatticeIterated n _) _ (instBoundedOrderIterated n _).toOrderTop _ θ) := by
  apply (iteratedConOrderIso (n + 1) L).symm_apply_eq.mpr
  rw [iteratedConOrderIso_apply, iteratedCon_succ]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ← iteratedConOrderIso_apply,
    OrderIso.apply_symm_apply]
  exact (@conSum_restrictCon (Iterated n (fun j ↦ L j.castSucc)) (L (Fin.last (n + 1)))
    (instLatticeIterated n _) _ (instBoundedOrderIterated n _).toOrderTop _ θ).symm

/-- Top-summand component of the inverse of `OrdinalSum.iteratedConOrderIso` at `n + 1`. -/
@[simp, grind =]
lemma iteratedConOrderIso_succ_symm_apply_last {n : ℕ} {L : Fin (n + 2) → Type u}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] (θ : LatticeCon (Iterated (n + 1) L)) :
    (iteratedConOrderIso (n + 1) L).symm θ (Fin.last (n + 1)) =
      @restrictConRight (Iterated n (fun i ↦ L i.castSucc)) (L (Fin.last (n + 1)))
        (instLatticeIterated n _) _ (instBoundedOrderIterated n _).toOrderTop _ θ := by
  rw [iteratedConOrderIso_succ_symm, Fin.snoc_last]

/-- Lower-prefix component of the inverse of `OrdinalSum.iteratedConOrderIso` at `n + 1`. -/
@[simp, grind =]
lemma iteratedConOrderIso_succ_symm_apply_castSucc {n : ℕ} {L : Fin (n + 2) → Type u}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
    (θ : LatticeCon (Iterated (n + 1) L)) (i : Fin (n + 1)) :
    (iteratedConOrderIso (n + 1) L).symm θ i.castSucc =
      (iteratedConOrderIso n (fun j ↦ L j.castSucc)).symm
        (@restrictConLeft (Iterated n (fun j ↦ L j.castSucc)) (L (Fin.last (n + 1)))
          (instLatticeIterated n _) _ (instBoundedOrderIterated n _).toOrderTop _ θ) i := by
  rw [iteratedConOrderIso_succ_symm, Fin.snoc_castSucc]

/-- Pullback of `OrdinalSum.iteratedCon` along `OrdinalSum.iteratedMap` splits componentwise. -/
theorem comap_iteratedMap : ∀ (n : ℕ) {L : Fin (n + 1) → Type u} {M : Fin (n + 1) → Type v}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
    [∀ i, Lattice (M i)] [∀ i, BoundedOrder (M i)]
    (f : ∀ i, BoundedLatticeHom (L i) (M i)) (β : ∀ i, LatticeCon (M i)),
    LatticeCon.comap (iteratedMap n f) (iteratedCon β) =
      iteratedCon (fun i ↦ LatticeCon.comap (f i) (β i))
  | 0, _, _, _, _, _, _, _, _ => rfl
  | m + 1, L, M, _, _, _, _, f, β =>
    (@comap_mapBoundedLatticeHom_conSum
      (Iterated m (fun i ↦ L i.castSucc)) (L (Fin.last (m + 1)))
      (Iterated m (fun i ↦ M i.castSucc)) (M (Fin.last (m + 1)))
      (instLatticeIterated m _) (instBoundedOrderIterated m _) _ _
      (instLatticeIterated m _) (instBoundedOrderIterated m _) _ _
      (iteratedMap m fun i ↦ f i.castSucc) (f (Fin.last (m + 1)))
      (iteratedCon fun i ↦ β i.castSucc) (β (Fin.last (m + 1)))).trans
      (congrArg (fun γ ↦ @conSum (Iterated m (fun i ↦ L i.castSucc)) (L (Fin.last (m + 1)))
        (instLatticeIterated m _) _ (instBoundedOrderIterated m _).toOrderTop _
        γ (LatticeCon.comap (f (Fin.last (m + 1))) (β (Fin.last (m + 1)))))
        (comap_iteratedMap m (fun i ↦ f i.castSucc) (fun i ↦ β i.castSucc)))

/-- Congruence kernel of `OrdinalSum.iteratedMap` is the iterated ordinal sum of the component
kernels. -/
theorem ker_iteratedMap (n : ℕ) {L : Fin (n + 1) → Type u} {M : Fin (n + 1) → Type v}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
    [∀ i, Lattice (M i)] [∀ i, BoundedOrder (M i)]
    (f : ∀ i, BoundedLatticeHom (L i) (M i)) :
    LatticeCon.ker (iteratedMap n f) = iteratedCon (fun i ↦ LatticeCon.ker (f i)) := by
  have hbot : (⊥ : LatticeCon (Iterated n M)) = iteratedCon (fun _ ↦ ⊥) :=
    ((iteratedConOrderIso n M).map_bot).symm
  rw [← LatticeCon.comap_bot_eq_ker, hbot, comap_iteratedMap]
  rfl

/-- `OrdinalSum.iteratedCon β` is prime if and only if there exists an index `i` such that `β i` is
prime and `β j = ⊤` for all `j ≠ i`. -/
theorem isPrime_iteratedCon_iff {n : ℕ} {L : Fin (n + 1) → Type u}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] {β : ∀ i, LatticeCon (L i)} :
    (iteratedCon β).IsPrime ↔
      ∃ i : Fin (n + 1), (β i).IsPrime ∧ ∀ j : Fin (n + 1), j ≠ i → β j = ⊤ := by
  rw [LatticeCon.isPrime_def, iteratedCon_def, (iteratedConOrderIso n L).infPrime_iff,
    Pi.infPrime_iff]
  simp only [LatticeCon.isPrime_def]

end OrdinalSum

end IteratedOrdinalSums

section PrimeIffCoatomClass

/-- Characterization of `IsCoatom` in a binary product of bounded-above partial orders. -/
theorem Prod.isCoatom_iff {A B : Type*} [PartialOrder A] [OrderTop A]
    [PartialOrder B] [OrderTop B] {p : A × B} :
    IsCoatom p ↔ (IsCoatom p.1 ∧ p.2 = ⊤) ∨ (p.1 = ⊤ ∧ IsCoatom p.2) := by
  constructor
  · rintro ⟨hne, hmax⟩
    by_cases hp1 : p.1 = ⊤
    · refine Or.inr ⟨hp1, fun hp2 ↦ hne (Prod.ext hp1 hp2), fun b hpb ↦ ?_⟩
      have hlt : p < (⊤, b) := lt_of_le_of_ne ⟨hp1 ▸ le_rfl, hpb.le⟩
        (fun heq ↦ hpb.ne (congrArg Prod.snd heq))
      exact congrArg Prod.snd (hmax (⊤, b) hlt)
    · have hp2 : p.2 = ⊤ := by
        have hlt : p < (⊤, p.2) := lt_of_le_of_ne ⟨le_top, le_rfl⟩
          (fun heq ↦ hp1 (congrArg Prod.fst heq))
        exact congrArg Prod.snd (hmax (⊤, p.2) hlt)
      refine Or.inl ⟨⟨hp1, fun a hpa ↦ ?_⟩, hp2⟩
      have hlt : p < (a, ⊤) := lt_of_le_of_ne ⟨hpa.le, hp2 ▸ le_rfl⟩
        (fun heq ↦ hpa.ne (congrArg Prod.fst heq))
      exact congrArg Prod.fst (hmax (a, ⊤) hlt)
  · rintro (⟨⟨hne1, hmax1⟩, hp2⟩ | ⟨hp1, ⟨hne2, hmax2⟩⟩)
    · refine ⟨fun htop ↦ hne1 (congrArg Prod.fst htop), fun q hlt ↦ ?_⟩
      have hq2 : q.2 = ⊤ := top_le_iff.mp (hp2 ▸ hlt.le.2)
      have hlt1 : p.1 < q.1 := lt_of_le_of_ne hlt.le.1
        (fun heq ↦ hlt.ne (Prod.ext heq (hp2.trans hq2.symm)))
      exact Prod.ext (hmax1 q.1 hlt1) hq2
    · refine ⟨fun htop ↦ hne2 (congrArg Prod.snd htop), fun q hlt ↦ ?_⟩
      have hq1 : q.1 = ⊤ := top_le_iff.mp (hp1 ▸ hlt.le.1)
      have hlt2 : p.2 < q.2 := lt_of_le_of_ne hlt.le.2
        (fun heq ↦ hlt.ne (Prod.ext (hp1.trans hq1.symm) heq))
      exact Prod.ext hq1 (hmax2 q.2 hlt2)

/-- Characterization of `IsCoatom` in a dependent product of bounded-above partial orders. -/
theorem Pi.isCoatom_iff {ι : Type*} {α : ι → Type*}
    [∀ i, PartialOrder (α i)] [∀ i, OrderTop (α i)] {f : ∀ i, α i} :
    IsCoatom f ↔ ∃ i : ι, IsCoatom (f i) ∧ ∀ j : ι, j ≠ i → f j = ⊤ := by
  classical
  constructor
  · rintro ⟨hne, hmax⟩
    have hex : ∃ i : ι, f i ≠ ⊤ := by by_contra! hall; exact hne (funext hall)
    obtain ⟨i, hfi⟩ := hex
    have hj_top : ∀ j : ι, j ≠ i → f j = ⊤ := by
      intro j hji
      by_cases hfj : f j = ⊤
      · exact hfj
      · have hlt : f < Function.update (⊤ : ∀ k, α k) i (f i) :=
          lt_of_le_of_ne (fun k ↦ by
              by_cases hki : k = i
              · subst hki; simp
              · simp [Function.update_of_ne hki])
            (fun heq ↦ hfj (by simpa [Function.update_of_ne hji] using congrFun heq j))
        have heq_top := hmax (Function.update (⊤ : ∀ k, α k) i (f i)) hlt
        exact (hfi (by simpa using congrFun heq_top i)).elim
    refine ⟨i, ⟨hfi, fun a hia ↦ ?_⟩, hj_top⟩
    have hlt : f < Function.update f i a :=
      lt_of_le_of_ne (fun k ↦ by
          by_cases hki : k = i
          · subst hki; simpa using hia.le
          · simp [Function.update_of_ne hki])
        (fun heq ↦ hia.ne (by simpa using congrFun heq i))
    simpa using congrFun (hmax (Function.update f i a) hlt) i
  · rintro ⟨i, ⟨hfi, hmaxi⟩, hj_top⟩
    refine ⟨fun htop ↦ hfi (congrFun htop i), fun g hfg ↦ funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      have hlt_i : f j < g j := lt_of_le_of_ne (hfg.le j) fun heq ↦ hfg.ne (funext fun k ↦ by
        by_cases hki : k = j
        · subst hki; exact heq
        · exact (hj_top k hki).trans (top_le_iff.mp (hj_top k hki ▸ hfg.le k)).symm)
      exact hmaxi (g j) hlt_i
    · exact top_le_iff.mp (hj_top j hji ▸ hfg.le j)

namespace LatticeCon

/-- Predicate asserting that prime congruences on `L` coincide with coatoms of `LatticeCon L`, i.e.,
$\mathrm{Spec}_{\mathrm{Con}}(L) = \mathrm{Max}(\mathrm{Con}(L))$. -/
def HasPrimeIffCoatom (L : Type*) [Lattice L] : Prop :=
  ∀ c : LatticeCon L, c.IsPrime ↔ IsCoatom c

/-- Explicit characterization of `LatticeCon.HasPrimeIffCoatom`. -/
@[simp, grind =]
theorem hasPrimeIffCoatom_iff (L : Type*) [Lattice L] :
    HasPrimeIffCoatom L ↔ ∀ c : LatticeCon L, c.IsPrime ↔ IsCoatom c :=
  Iff.rfl

/-- Every lattice whose congruence lattice is complemented satisfies
`LatticeCon.HasPrimeIffCoatom`. -/
theorem HasPrimeIffCoatom.of_complemented_con (L : Type*) [Lattice L]
    [ComplementedLattice (LatticeCon L)] : HasPrimeIffCoatom L :=
  fun _ ↦ isPrime_iff_isCoatom_of_complemented

/-- Every bounded distributive lattice satisfies `LatticeCon.HasPrimeIffCoatom`. -/
theorem HasPrimeIffCoatom.of_distrib (D : Type*) [DistribLattice D] [BoundedOrder D] :
    HasPrimeIffCoatom D :=
  fun _ ↦ distrib_isPrime_iff_isCoatom

/-- Every finite modular lattice satisfies `LatticeCon.HasPrimeIffCoatom`. -/
theorem HasPrimeIffCoatom.of_finite_modular (L : Type*) [Lattice L] [Finite L]
    [IsModularLattice L] : HasPrimeIffCoatom L := by
  have hcomp := complementedLattice_of_wellFounded_isModularLattice L
  exact fun c ↦ @isPrime_iff_isCoatom_of_complemented L _ hcomp c

/-- Every bounded relatively complemented lattice satisfying the ascending chain condition
(`WellFoundedGT`) satisfies `LatticeCon.HasPrimeIffCoatom`. -/
theorem HasPrimeIffCoatom.of_isRelativelyComplemented {L : Type*} [Lattice L] [BoundedOrder L]
    [WellFoundedGT L] (hrc : IsRelativelyComplemented L) : HasPrimeIffCoatom L := by
  have hcomp := complementedLattice_of_isRelativelyComplemented hrc
  exact fun c ↦ @isPrime_iff_isCoatom_of_complemented L _ hcomp c

/-- Closure of `LatticeCon.HasPrimeIffCoatom` under binary direct products of nonempty lattices. -/
theorem HasPrimeIffCoatom.prod {L M : Type*} [Lattice L] [Lattice M] [Nonempty L] [Nonempty M]
    (hL : HasPrimeIffCoatom L) (hM : HasPrimeIffCoatom M) :
    HasPrimeIffCoatom (L × M) := by
  intro θ
  let p := (prodOrderIso L M).symm θ
  have hθ : θ = prodOrderIso L M p := ((prodOrderIso L M).apply_symm_apply θ).symm
  rw [hθ, isPrime_def, (prodOrderIso L M).infPrime_iff, (prodOrderIso L M).isCoatom_iff,
    Prod.infPrime_iff, Prod.isCoatom_iff]
  exact or_congr (and_congr (hL p.1) Iff.rfl) (and_congr Iff.rfl (hM p.2))

/-- Closure of `LatticeCon.HasPrimeIffCoatom` under `Fin`-indexed direct products of nonempty
lattices. -/
theorem HasPrimeIffCoatom.finPi {n : ℕ} {L : Fin n → Type*}
    [∀ i, Lattice (L i)] [∀ i, Nonempty (L i)] (hL : ∀ i, HasPrimeIffCoatom (L i)) :
    HasPrimeIffCoatom (∀ i : Fin n, L i) := by
  intro θ
  let c := (finPiOrderIso n L).symm θ
  have hθ : θ = finPiOrderIso n L c := ((finPiOrderIso n L).apply_symm_apply θ).symm
  rw [hθ, isPrime_def, (finPiOrderIso n L).infPrime_iff, (finPiOrderIso n L).isCoatom_iff,
    Pi.infPrime_iff, Pi.isCoatom_iff]
  exact exists_congr fun i ↦ and_congr (hL i (c i)) Iff.rfl

/-- Closure of `LatticeCon.HasPrimeIffCoatom` under binary glued ordinal sums (`OrdinalSum`). -/
theorem HasPrimeIffCoatom.ordinalSum {L M : Type*} [Lattice L] [OrderTop L]
    [Lattice M] [OrderBot M] (hL : HasPrimeIffCoatom L) (hM : HasPrimeIffCoatom M) :
    HasPrimeIffCoatom (OrdinalSum L M) := by
  intro θ
  let p := (OrdinalSum.conOrderIso L M).symm θ
  have hθ : θ = OrdinalSum.conOrderIso L M p :=
    ((OrdinalSum.conOrderIso L M).apply_symm_apply θ).symm
  rw [hθ, isPrime_def, (OrdinalSum.conOrderIso L M).infPrime_iff,
    (OrdinalSum.conOrderIso L M).isCoatom_iff, Prod.infPrime_iff, Prod.isCoatom_iff]
  exact or_congr (and_congr (hL p.1) Iff.rfl) (and_congr Iff.rfl (hM p.2))

/-- Closure of `LatticeCon.HasPrimeIffCoatom` under finite $(n + 1)$-ary iterated glued ordinal
sums (`OrdinalSum.Iterated`). -/
theorem HasPrimeIffCoatom.iteratedOrdinalSum {n : ℕ} {L : Fin (n + 1) → Type*}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] (hL : ∀ i, HasPrimeIffCoatom (L i)) :
    HasPrimeIffCoatom (OrdinalSum.Iterated n L) := by
  intro θ
  let c := (OrdinalSum.iteratedConOrderIso n L).symm θ
  have hθ : θ = OrdinalSum.iteratedConOrderIso n L c :=
    ((OrdinalSum.iteratedConOrderIso n L).apply_symm_apply θ).symm
  rw [hθ, isPrime_def, (OrdinalSum.iteratedConOrderIso n L).infPrime_iff,
    (OrdinalSum.iteratedConOrderIso n L).isCoatom_iff, Pi.infPrime_iff, Pi.isCoatom_iff]
  exact exists_congr fun i ↦ and_congr (hL i (c i)) Iff.rfl

end LatticeCon

end PrimeIffCoatomClass

section PentagonCounterexample

/-- The five-element non-modular pentagon lattice $\mathcal{N}_5 = \{\bot < a < b < \top,\;
\bot < c < \top\}$. -/
inductive PentagonN5 : Type
  /-- Bottom element of $\mathcal{N}_5$. -/
  | bot
  /-- Lower element of the two-element side chain $a < b$. -/
  | a
  /-- Upper element of the two-element side chain $a < b$. -/
  | b
  /-- Incomparable side element $c$ with $a \sqcup c = \top$ and $b \sqcap c = \bot$. -/
  | c
  /-- Top element of $\mathcal{N}_5$. -/
  | top
  deriving DecidableEq

namespace PentagonN5

/-- `PentagonN5` is nontrivial, witnessed by `bot ≠ top`. -/
instance instNontrivial : Nontrivial PentagonN5 := ⟨⟨bot, top, by decide⟩⟩

/-- Binary join operation on `PentagonN5`. -/
def supFun : PentagonN5 → PentagonN5 → PentagonN5
  | bot, x | x, bot => x
  | top, _ | _, top => top
  | a, a => a
  | a, b | b, a | b, b => b
  | c, c => c
  | a, c | c, a | b, c | c, b => top

/-- Binary meet operation on `PentagonN5`. -/
def infFun : PentagonN5 → PentagonN5 → PentagonN5
  | top, x | x, top => x
  | bot, _ | _, bot => bot
  | a, a | a, b | b, a => a
  | b, b => b
  | c, c => c
  | a, c | c, a | b, c | c, b => bot

/-- Canonical pentagon lattice structure on `PentagonN5`. -/
instance instLattice : Lattice PentagonN5 where
  sup := supFun
  inf := infFun
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- The unique proper non-bottom congruence on `PentagonN5`, collapsing `{a, b}`. -/
def midCon : LatticeCon PentagonN5 where
  r x y := x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    by intro x y; cases x <;> cases y <;> decide,
    by intro x y z; cases x <;> cases y <;> cases z <;> decide⟩
  inf {w x y z} := by cases w <;> cases x <;> cases y <;> cases z <;> decide
  sup {w x y z} := by cases w <;> cases x <;> cases y <;> cases z <;> decide

/-- Definitional relation of the proper congruence `PentagonN5.midCon`. -/
lemma midCon_def :
    (midCon : PentagonN5 → PentagonN5 → Prop) =
      fun x y ↦ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := rfl

/-- Relational characterization of `PentagonN5.midCon`: two elements are equivalent iff they are
equal or form the pair `{a, b}`. -/
@[simp, grind =]
lemma midCon_apply (x y : PentagonN5) :
    midCon x y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := Iff.rfl

private lemma rel_a_b_of_ne_bot {α : LatticeCon PentagonN5} (hα : ¬ α ≤ ⊥) : α a b := by
  obtain ⟨u, v, huv, hne⟩ : ∃ u v : PentagonN5, α u v ∧ u ≠ v := by
    by_contra! h0; exact hα fun x y hxy ↦ h0 x y hxy
  suffices hord : ∀ x y : PentagonN5, supFun x y = y → x ≠ y → α x y → α a b by
    refine hord (u ⊓ v) (u ⊔ v) (inf_le_sup (a := u) (b := v)) (fun heq ↦ hne (le_antisymm ?_ ?_))
      (α.r_inf_sup_iff.mpr huv)
    exacts [le_sup_left.trans (heq.symm.le.trans inf_le_right),
      le_sup_right.trans (heq.symm.le.trans inf_le_left)]
  intro x y hle hxy hrel
  cases x <;> cases y
  all_goals try exact (hxy rfl).elim
  all_goals try (exfalso; revert hle; decide)
  · exact α.trans (α.symm hrel) (α.inf (α.sup hrel (α.refl c) : α c top) (α.refl b))
  · exact α.trans (α.symm (α.inf (α.sup hrel (α.refl c) : α c top) (α.refl a))) hrel
  · exact α.inf (α.sup hrel (α.refl a) : α a top) (α.refl b)
  · exact α.trans (α.symm (α.inf hrel (α.refl a) : α bot a)) (α.inf hrel (α.refl b) : α bot b)
  · exact hrel
  · exact α.inf hrel (α.refl b)
  · exact α.inf (α.sup (α.inf hrel (α.refl c) : α bot c) (α.refl a) : α a top) (α.refl b)
  · exact α.trans (α.symm (α.inf hrel (α.refl a) : α bot a)) (α.inf hrel (α.refl b) : α bot b)

/-- On `PentagonN5`, the bottom congruence `⊥` is meet-prime. -/
theorem bot_isPrime : (⊥ : LatticeCon PentagonN5).IsPrime := by
  rw [LatticeCon.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun α β hle ↦ ?_⟩
  · exact PentagonN5.noConfusion ((LatticeCon.ext_iff.mp htop bot top).mpr trivial)
  · by_contra! hnot
    exact PentagonN5.noConfusion (hle ⟨rel_a_b_of_ne_bot hnot.1, rel_a_b_of_ne_bot hnot.2⟩)

/-- On `PentagonN5`, the bottom congruence `⊥` is not a coatom of `LatticeCon PentagonN5`. -/
theorem not_isCoatom_bot : ¬ IsCoatom (⊥ : LatticeCon PentagonN5) := by
  intro ⟨_, hmax⟩
  have hlt : (⊥ : LatticeCon PentagonN5) < midCon :=
    lt_of_le_of_ne bot_le fun heq ↦ PentagonN5.noConfusion
      ((LatticeCon.ext_iff.mp heq.symm a b).mp (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hbc : midCon bot top := (LatticeCon.ext_iff.mp (hmax midCon hlt) bot top).mpr trivial
  rcases hbc with h | ⟨h, _⟩ | ⟨h, _⟩ <;> exact PentagonN5.noConfusion h

/-- The five-element pentagon lattice `PentagonN5` fails `LatticeCon.HasPrimeIffCoatom`. -/
theorem not_hasPrimeIffCoatom : ¬ LatticeCon.HasPrimeIffCoatom PentagonN5 :=
  fun h ↦ not_isCoatom_bot ((h ⊥).mp bot_isPrime)

end PentagonN5

namespace LatticeCon

/-- Non-vacuity witness for `LatticeCon.HasPrimeIffCoatom` on a nontrivial carrier (`Bool`). -/
theorem exists_hasPrimeIffCoatom :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Lattice L), HasPrimeIffCoatom L :=
  ⟨Bool, inferInstance, inferInstance, HasPrimeIffCoatom.of_distrib Bool⟩

/-- Non-tautology witness for `LatticeCon.HasPrimeIffCoatom` on a nontrivial carrier
(`PentagonN5`). -/
theorem exists_not_hasPrimeIffCoatom :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Lattice L), ¬ HasPrimeIffCoatom L :=
  ⟨PentagonN5, inferInstance, inferInstance, PentagonN5.not_hasPrimeIffCoatom⟩

end LatticeCon

end PentagonCounterexample
