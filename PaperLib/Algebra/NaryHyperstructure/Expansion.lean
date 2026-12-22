module

public import PaperLib.Algebra.NaryHyperstructure.MaximalPrime

import PaperLib.Algebra.NaryHyperstructure.Examples
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Hyperideal Expansions, Colon Hyperideals, Morphism Push-Pull, and `J`-Hyperideals

This module develops colon hyperideals, morphism push-pull, hyperideal expansions, intersection-
preserving expansions, compatible homomorphisms, and `n`-ary `J`-hyperideals on commutative
Krasner `(m, n)`-hyperrings under standard Lean axioms:

1. **Colon hyperideals (`NaryHyper.NaryHyperideal.colonSet`,
   `NaryHyper.NaryHyperideal.colonElem`)**: ideal quotients
   `(A : R) = {x | ∀ r ∈ R, nmulBin x r ∈ A}` and `(A : a) = A.colonSet {a}` with `@[simp]`
   membership, monotonicity, antitonicity, top characterization, lattice meet preservation, and
   iterated colon identities.
2. **Pullback, pushforward, and kernel (`NaryHyper.NaryHyperideal.comap`,
   `NaryHyper.NaryHyperideal.map`, `NaryHyper.KrasnerMnHom.ker`)**: functorial action of
   `NaryHyper.KrasnerMnHom` on hyperideals, including kernel invariance, meet and colon pullback,
   and primality pullback.
3. **Hyperideal expansions (`NaryHyper.HyperidealExpansion`)**: extensive, monotone endomaps on
   `NaryHyper.NaryHyperideal G m n` equipped with `PartialOrder`, `id` (`δ₀`), `top` (`δ_G`),
   `maxInter` (`δ_M`, meeting maximal hyperideals above `A`), `colon` (`I ↦ (I : R)`),
   composition `comp`, intersection preservation (`IsIntersectionPreserving`), and compatible
   homomorphisms (`IsCompatHom`).
4. **`n`-ary `J`-hyperideals (`NaryHyper.NaryHyperideal.IsJHyperideal`)**: proper hyperideals
   absorbing cofactors whose removed entry avoids the Jacobson radical, binary characterization,
   inclusion `A ≤ jacobson G m n`, and multivalued / non-prime witnesses.

## Main definitions

- `NaryHyper.NaryHyperideal.colonSet`, `NaryHyper.NaryHyperideal.colonElem`: set and element
  colon hyperideals.
- `NaryHyper.NaryHyperideal.comap`, `NaryHyper.NaryHyperideal.map`, `NaryHyper.KrasnerMnHom.ker`:
  pullback, surjective pushforward, and kernel of unital good homomorphisms.
- `NaryHyper.HyperidealExpansion`, `NaryHyper.HyperidealExpansion.instPartialOrder`,
  `NaryHyper.HyperidealExpansion.id`, `NaryHyper.HyperidealExpansion.top`,
  `NaryHyper.HyperidealExpansion.maxInter`, `NaryHyper.HyperidealExpansion.colon`,
  `NaryHyper.HyperidealExpansion.comp`, `NaryHyper.HyperidealExpansion.IsIntersectionPreserving`,
  `NaryHyper.HyperidealExpansion.IsCompatHom`: hyperideal expansions, pointwise partial order,
  standard constructions, intersection preservation, and `δγ`-homomorphisms.
- `NaryHyper.NaryHyperideal.IsJHyperideal`: `n`-ary `J`-hyperideals relative to `jacobson`.

## Main results

- `NaryHyper.NaryHyperideal.mem_colonSet`, `NaryHyper.NaryHyperideal.colonSet_eq_top_iff`,
  `NaryHyper.NaryHyperideal.colonSet_eq_colonSet_span`,
  `NaryHyper.NaryHyperideal.colonSet_eq_iInf_colonElem`,
  `NaryHyper.NaryHyperideal.colonElem_colonElem`: calculus and lattice laws for colon hyperideals.
- `NaryHyper.NaryHyperideal.comap_map_eq_of_ker_le`, `NaryHyper.NaryHyperideal.comap_colonElem`,
  `NaryHyper.NaryHyperideal.ker_le_comap`, `NaryHyper.NaryHyperideal.IsPrime.comap`: push-pull
  and primality preservation along `KrasnerMnHom`.
- `NaryHyper.HyperidealExpansion.maxInter_bot`, `NaryHyper.HyperidealExpansion.IsCompatHom.map_eq`,
  `NaryHyper.HyperidealExpansion.isCompatHom_iff_map_eq_of_surjective`,
  `NaryHyper.HyperidealExpansion.IsIntersectionPreserving.colon`,
  `NaryHyper.HyperidealExpansion.IsIntersectionPreserving.map_biInf_finset`: expansion order,
  intersection preservation, and compatible-homomorphism transport.
- `NaryHyper.NaryHyperideal.isJHyperideal_iff_nmulBin`,
  `NaryHyper.NaryHyperideal.IsJHyperideal.le_jacobson`,
  `NaryHyper.exists_isJHyperideal_not_isPrime`, `NaryHyper.exists_nontrivial_hyperidealExpansion`,
  `NaryHyper.exists_nontrivial_colonElem`: `J`-hyperideal characterizations and nontrivial
  witnesses.

## References

- R. Ameri and M. Norouzi, *Prime and primary hyperideals in Krasner $(m, n)$-hyperrings*,
  European J. Combin. **34** (2013), no. 2, 379–390, `doi:10.1016/j.ejc.2012.08.002`.
- S. Mirvakili and B. Davvaz, *Relations on Krasner $(m,n)$-hyperrings*, European J. Combin.
  **31** (2010), no. 3, 790–802, `doi:10.1016/j.ejc.2009.07.006`.
- B. Davvaz, *Polygroup Theory and Related Systems*, World Scientific, 2012,
  `doi:10.1142/8593`.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- A. Jaber, *Properties of $\phi$-$\delta$-primary and $2$-absorbing $\delta$-primary ideals of
  commutative rings*, Asian-Eur. J. Math. **13** (2020), no. 1, 2050026,
  `doi:10.1142/s1793557120500266`.
- N. Jacobson, *Structure of Rings*, Amer. Math. Soc., Providence, RI, 1956,
  ISBN `9780821810378`.
* Mahdi Anbarloei, *Merging N-hyperideals and J-hyperideals in one frame*, arXiv:2405.01294
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NaryHyper

/-! ### Section 1: Colon Hyperideals (`NaryHyperideal.colonSet`, `NaryHyperideal.colonElem`) -/

namespace NaryHyperideal

section Colon
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- The colon hyperideal `(A : R) = {x ∈ G | ∀ r ∈ R, nmulBin x r ∈ A}` for a subset
`R : Set G`. -/
@[expose] def colonSet (A : NaryHyperideal G m n) (R : Set G) : NaryHyperideal G m n :=
  ofBinary {x : G | ∀ r ∈ R, CommKrasnerMnHyperring.nmulBin (n := n) x r ∈ A}
    (fun r _ ↦ by simpa using A.zero_mem)
    (fun hx r hr ↦ by rw [CommKrasnerMnHyperring.neg_nmulBin]; exact A.neg_mem (hx r hr))
    (fun {x y} hx hy z hz r hr ↦ by
      have hz' : CommKrasnerMnHyperring.nmulBin (n := n) z r ∈
          (CommKrasnerMnHyperring.nmulBin (n := n) · r) ''
            NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 x y) :=
        ⟨z, hz, rfl⟩
      have hpad : (fun j ↦ CommKrasnerMnHyperring.nmulBin (n := n)
            (NaryHyper.pairPad (n := m) 0 x y j) r) =
          NaryHyper.pairPad (n := m) 0 (CommKrasnerMnHyperring.nmulBin (n := n) x r)
            (CommKrasnerMnHyperring.nmulBin (n := n) y r) := by
        ext j; simp only [NaryHyper.pairPad_apply]; split_ifs <;> simp
      rw [CommKrasnerMnHyperring.haddN_nmulBin, hpad] at hz'
      exact A.haddN_pairPad_mem (hx r hr) (hy r hr) hz')
    (fun s {x} hx r hr ↦ by
      rw [CommKrasnerMnHyperring.nmulBin_assoc]
      exact nmulBin_mem_right s (hx r hr))

/-- Membership characterization for `NaryHyperideal.colonSet`. -/
@[simp] theorem mem_colonSet {A : NaryHyperideal G m n} {R : Set G} {x : G} :
    x ∈ A.colonSet R ↔ ∀ r ∈ R, CommKrasnerMnHyperring.nmulBin (n := n) x r ∈ A :=
  mem_ofBinary

/-- Every hyperideal is contained in `A.colonSet R`. -/
theorem le_colonSet (A : NaryHyperideal G m n) (R : Set G) : A ≤ A.colonSet R := by
  intro x hx; rw [mem_colonSet]; intro r _; exact nmulBin_mem_left hx r

/-- Monotonicity of `colonSet` in the target hyperideal. -/
theorem colonSet_mono {A B : NaryHyperideal G m n} (hAB : A ≤ B) (R : Set G) :
    A.colonSet R ≤ B.colonSet R := fun _ hx ↦ by
  rw [mem_colonSet] at hx ⊢; exact fun r hr ↦ hAB (hx r hr)

/-- Antitonicity of `colonSet` in the subset `R`. -/
theorem colonSet_anti (A : NaryHyperideal G m n) {R₁ R₂ : Set G} (hR : R₁ ⊆ R₂) :
    A.colonSet R₂ ≤ A.colonSet R₁ := fun _ hx ↦ by
  rw [mem_colonSet] at hx ⊢; exact fun r hr ↦ hx r (hR hr)

/-- `A.colonSet R = ⊤` if and only if `R ⊆ A`. -/
theorem colonSet_eq_top_iff {A : NaryHyperideal G m n} {R : Set G} :
    A.colonSet R = ⊤ ↔ R ⊆ A := by
  rw [eq_top_iff_one_mem, mem_colonSet]
  simp only [CommKrasnerMnHyperring.one_nmulBin]; rfl

/-- `A.colonSet R ≠ ⊤` if and only if `¬ R ⊆ A`. -/
theorem colonSet_ne_top_iff {A : NaryHyperideal G m n} {R : Set G} :
    A.colonSet R ≠ ⊤ ↔ ¬ R ⊆ A :=
  colonSet_eq_top_iff.not

/-- Membership characterization for singleton colon `A.colonSet {x}`. -/
theorem mem_colonSet_singleton {A : NaryHyperideal G m n} {x y : G} :
    y ∈ A.colonSet {x} ↔ CommKrasnerMnHyperring.nmulBin (n := n) x y ∈ A := by
  rw [mem_colonSet]
  simp only [Set.mem_singleton_iff, forall_eq, CommKrasnerMnHyperring.nmulBin_comm]

/-- `A.colonSet R` equals `A.colonSet (span R : Set G)`. -/
theorem colonSet_eq_colonSet_span (A : NaryHyperideal G m n) (R : Set G) :
    A.colonSet R = A.colonSet (span (G := G) (m := m) (n := n) R : Set G) := by
  refine le_antisymm ?_ (A.colonSet_anti subset_span)
  intro x hx
  rw [mem_colonSet]
  have hsub : span (G := G) (m := m) (n := n) R ≤ A.colonSet {x} :=
    span_le.mpr fun r hr ↦ mem_colonSet_singleton.mpr (mem_colonSet.mp hx r hr)
  intro r hr
  exact mem_colonSet_singleton.mp (hsub hr)

/-- Underlying carrier set of `A.colonSet R`. -/
@[simp] theorem coe_colonSet (A : NaryHyperideal G m n) (R : Set G) :
    (A.colonSet R : Set G) = {x : G | ∀ r ∈ R, CommKrasnerMnHyperring.nmulBin (n := n) x r ∈ A} :=
  rfl

/-- Colon of the top hyperideal `⊤` is `⊤`. -/
@[simp] theorem colonSet_top (R : Set G) : (⊤ : NaryHyperideal G m n).colonSet R = ⊤ :=
  colonSet_eq_top_iff.mpr (Set.subset_univ R)

/-- Colon by the empty set is `⊤`. -/
@[simp] theorem colonSet_empty (A : NaryHyperideal G m n) : A.colonSet ∅ = ⊤ :=
  colonSet_eq_top_iff.mpr (Set.empty_subset _)

/-- `colonSet` preserves binary meets in the target hyperideal. -/
theorem colonSet_inf (A B : NaryHyperideal G m n) (R : Set G) :
    (A ⊓ B).colonSet R = A.colonSet R ⊓ B.colonSet R := by
  ext x
  simp only [mem_colonSet, mem_inf]
  exact ⟨fun h ↦ ⟨fun r hr ↦ (h r hr).1, fun r hr ↦ (h r hr).2⟩,
    fun h r hr ↦ ⟨h.1 r hr, h.2 r hr⟩⟩

/-- `colonSet` preserves arbitrary infima in the target hyperideal. -/
theorem colonSet_iInf {ι : Sort*} (A : ι → NaryHyperideal G m n) (R : Set G) :
    (⨅ i, A i).colonSet R = ⨅ i, (A i).colonSet R := by
  ext x
  simp only [mem_colonSet, mem_iInf]
  exact ⟨fun h i r hr ↦ h r hr i, fun h r hr i ↦ h i r hr⟩

/-- Colon by a union equals the meet of the colons. -/
theorem colonSet_union (A : NaryHyperideal G m n) (R₁ R₂ : Set G) :
    A.colonSet (R₁ ∪ R₂) = A.colonSet R₁ ⊓ A.colonSet R₂ := by
  ext x
  simp only [mem_colonSet, mem_inf, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun r hr ↦ h r (.inl hr), fun r hr ↦ h r (.inr hr)⟩,
    fun h r hr ↦ hr.elim (h.1 r) (h.2 r)⟩

/-- The element colon hyperideal `(A : a) = A.colonSet {a}` for an element `a : G`. -/
@[expose] def colonElem (A : NaryHyperideal G m n) (a : G) : NaryHyperideal G m n :=
  A.colonSet {a}

/-- Underlying carrier set of `A.colonElem a`. -/
@[simp] theorem coe_colonElem (A : NaryHyperideal G m n) (a : G) :
    (A.colonElem a : Set G) = {x : G | CommKrasnerMnHyperring.nmulBin (n := n) x a ∈ A} := by
  ext x
  simp [colonElem]

/-- Membership characterization for `NaryHyperideal.colonElem`. -/
@[simp] theorem mem_colonElem {A : NaryHyperideal G m n} {a x : G} :
    x ∈ A.colonElem a ↔ CommKrasnerMnHyperring.nmulBin (n := n) x a ∈ A := by
  simp [colonElem]

/-- Membership characterization for `NaryHyperideal.colonElem` directly in terms of `nmul`. -/
theorem mem_colonElem_iff_nmul {A : NaryHyperideal G m n} {a x : G} :
    x ∈ A.colonElem a ↔ NaryMul.nmul (NaryHyper.pairPad (n := n) 1 x a) ∈ A := by
  rw [mem_colonElem, CommKrasnerMnHyperring.nmulBin_def]

/-- Every hyperideal is contained in `A.colonElem a`. -/
theorem le_colonElem (A : NaryHyperideal G m n) (a : G) : A ≤ A.colonElem a :=
  A.le_colonSet {a}

/-- `A.colonElem a = ⊤` if and only if `a ∈ A`. -/
theorem colonElem_eq_top_iff {A : NaryHyperideal G m n} {a : G} : A.colonElem a = ⊤ ↔ a ∈ A := by
  rw [colonElem, colonSet_eq_top_iff, Set.singleton_subset_iff]
  rfl

/-- `A.colonElem a ≠ ⊤` if and only if `a ∉ A`. -/
theorem colonElem_ne_top_iff {A : NaryHyperideal G m n} {a : G} : A.colonElem a ≠ ⊤ ↔ a ∉ A :=
  colonElem_eq_top_iff.not

/-- Monotonicity of `colonElem` in the target hyperideal. -/
theorem colonElem_mono {A B : NaryHyperideal G m n} (hAB : A ≤ B) (a : G) :
    A.colonElem a ≤ B.colonElem a :=
  colonSet_mono hAB {a}

/-- Element colon of the top hyperideal `⊤` is `⊤`. -/
@[simp] theorem colonElem_top (a : G) : (⊤ : NaryHyperideal G m n).colonElem a = ⊤ :=
  colonElem_eq_top_iff.mpr (mem_top a)

/-- Element colon by `1` recovers `A`. -/
@[simp] theorem colonElem_one (A : NaryHyperideal G m n) : A.colonElem 1 = A := by
  ext x; rw [mem_colonElem, CommKrasnerMnHyperring.nmulBin_one]

/-- Element colon by `0` is `⊤`. -/
@[simp] theorem colonElem_zero (A : NaryHyperideal G m n) : A.colonElem 0 = ⊤ :=
  colonElem_eq_top_iff.mpr A.zero_mem

/-- `colonElem` preserves binary meets. -/
theorem colonElem_inf (A B : NaryHyperideal G m n) (a : G) :
    (A ⊓ B).colonElem a = A.colonElem a ⊓ B.colonElem a :=
  colonSet_inf A B {a}

/-- `colonElem` preserves arbitrary infima. -/
theorem colonElem_iInf {ι : Sort*} (A : ι → NaryHyperideal G m n) (a : G) :
    (⨅ i, A i).colonElem a = ⨅ i, (A i).colonElem a :=
  colonSet_iInf A {a}

/-- Iterated element colon reduces to the colon by `nmulBin a b`. -/
theorem colonElem_colonElem (A : NaryHyperideal G m n) (a b : G) :
    (A.colonElem a).colonElem b = A.colonElem (CommKrasnerMnHyperring.nmulBin (n := n) a b) := by
  ext x
  simp only [mem_colonElem, CommKrasnerMnHyperring.nmulBin_assoc,
    CommKrasnerMnHyperring.nmulBin_comm b a]

/-- Successive element colons commute. -/
theorem colonElem_comm (A : NaryHyperideal G m n) (a b : G) :
    (A.colonElem a).colonElem b = (A.colonElem b).colonElem a := by
  rw [colonElem_colonElem, colonElem_colonElem, CommKrasnerMnHyperring.nmulBin_comm]

/-- A set colon equals the infimum of the element colons over the subset. -/
theorem colonSet_eq_iInf_colonElem (A : NaryHyperideal G m n) (R : Set G) :
    A.colonSet R = ⨅ r ∈ R, A.colonElem r := by
  ext x; simp only [mem_colonSet, mem_iInf, mem_colonElem]

end Colon

/-! ### Section 2: Pullback (`comap`), Pushforward (`map`), and Kernel (`KrasnerMnHom.ker`) -/

section Morphism
variable {G₁ G₂ G₃ : Type*} {m n : ℕ}
  [CommKrasnerMnHyperring G₁ m n] [CommKrasnerMnHyperring G₂ m n] [CommKrasnerMnHyperring G₃ m n]

/-- Pullback (contraction) `A₂.comap ψ` of a hyperideal along `ψ : KrasnerMnHom G₁ G₂ m n`. -/
@[expose] def comap (ψ : KrasnerMnHom G₁ G₂ m n) (A₂ : NaryHyperideal G₂ m n) :
    NaryHyperideal G₁ m n where
  carrier := ψ ⁻¹' (A₂ : Set G₂)
  zero_mem' := by change ψ 0 ∈ A₂; rw [ψ.map_zero]; exact A₂.zero_mem
  neg_mem' := fun {x} hx ↦ by
    change ψ (-x) ∈ A₂; rw [ψ.map_neg]; exact A₂.neg_mem hx
  haddN_mem' := fun {v} hv z hz ↦ by
    change ψ z ∈ A₂
    exact A₂.haddN_mem (fun i ↦ hv i) (ψ.mem_haddN_map hz)
  nmul_mem' := fun {v} ⟨i, hi⟩ ↦ by
    change ψ (NaryMul.nmul v) ∈ A₂; rw [ψ.map_nmul]
    exact A₂.nmul_mem ⟨i, hi⟩

/-- Underlying set of `A₂.comap ψ`. -/
@[simp] theorem coe_comap (ψ : KrasnerMnHom G₁ G₂ m n) (A₂ : NaryHyperideal G₂ m n) :
    ((A₂.comap ψ : NaryHyperideal G₁ m n) : Set G₁) = ψ ⁻¹' (A₂ : Set G₂) := rfl

/-- Membership characterization for `NaryHyperideal.comap`. -/
@[simp] theorem mem_comap {ψ : KrasnerMnHom G₁ G₂ m n} {A₂ : NaryHyperideal G₂ m n} {x : G₁} :
    x ∈ A₂.comap ψ ↔ ψ x ∈ A₂ := Iff.rfl

/-- Monotonicity of `NaryHyperideal.comap`. -/
theorem comap_mono (ψ : KrasnerMnHom G₁ G₂ m n) {A₂ B₂ : NaryHyperideal G₂ m n} (h : A₂ ≤ B₂) :
    A₂.comap ψ ≤ B₂.comap ψ := fun _ hx ↦ h hx

/-- Pullback of `⊤` is `⊤`. -/
@[simp] theorem comap_top (ψ : KrasnerMnHom G₁ G₂ m n) :
    (⊤ : NaryHyperideal G₂ m n).comap ψ = ⊤ := by ext x; simp

/-- Pullback of a proper hyperideal is proper. -/
theorem comap_ne_top_of_ne_top (ψ : KrasnerMnHom G₁ G₂ m n) {A₂ : NaryHyperideal G₂ m n}
    (hA₂ : A₂ ≠ ⊤) : A₂.comap ψ ≠ ⊤ := by
  rw [ne_top_iff_one_notMem, mem_comap, ψ.map_one]
  exact ne_top_iff_one_notMem.mp hA₂

/-- Pullback commutes with `sInf`. -/
theorem comap_sInf (ψ : KrasnerMnHom G₁ G₂ m n) (S : Set (NaryHyperideal G₂ m n)) :
    (sInf S).comap ψ = sInf ((comap ψ) '' S) := by
  ext x; simp

/-- Pullback along a surjective `KrasnerMnHom` is injective on hyperideals. -/
theorem comap_injective_of_surjective {ψ : KrasnerMnHom G₁ G₂ m n}
    (hψ : Function.Surjective ψ) : Function.Injective (comap ψ) := by
  intro A₂ B₂ hAB; ext y
  obtain ⟨x, rfl⟩ := hψ y
  exact (mem_comap (ψ := ψ)).symm.trans ((SetLike.ext_iff.mp hAB x).trans mem_comap)

/-- Pullback of a prime hyperideal is prime. -/
theorem IsPrime.comap {ψ : KrasnerMnHom G₁ G₂ m n} {P₂ : NaryHyperideal G₂ m n} (hP₂ : P₂.IsPrime) :
    (P₂.comap ψ).IsPrime := by
  rw [isPrime_iff_nmulBin]
  refine ⟨comap_ne_top_of_ne_top ψ hP₂.ne_top, fun x y hxy ↦ ?_⟩
  rw [mem_comap, ψ.map_nmulBin] at hxy
  exact hP₂.mem_or_mem hxy

/-- Composition of pullbacks along composable `KrasnerMnHom`s. -/
theorem comap_comp (ψ₂ : KrasnerMnHom G₂ G₃ m n) (ψ₁ : KrasnerMnHom G₁ G₂ m n)
    (A₃ : NaryHyperideal G₃ m n) : A₃.comap (ψ₂.comp ψ₁) = (A₃.comap ψ₂).comap ψ₁ := rfl

/-- Pullback along `KrasnerMnHom.id` is the identity. -/
@[simp] theorem comap_id (A : NaryHyperideal G₁ m n) :
    A.comap (KrasnerMnHom.id G₁ m n) = A := rfl

/-- Pullback commutes with binary meets. -/
@[simp] theorem comap_inf (ψ : KrasnerMnHom G₁ G₂ m n) (A₂ B₂ : NaryHyperideal G₂ m n) :
    (A₂ ⊓ B₂).comap ψ = A₂.comap ψ ⊓ B₂.comap ψ := by
  ext x; simp

/-- Pullback commutes with element colon hyperideals. -/
theorem comap_colonElem (ψ : KrasnerMnHom G₁ G₂ m n) (A₂ : NaryHyperideal G₂ m n) (a : G₁) :
    (A₂.colonElem (ψ a)).comap ψ = (A₂.comap ψ).colonElem a := by
  ext x; simp only [mem_comap, mem_colonElem, ← ψ.map_nmulBin]

/-- Pushforward `A₁.map ψ hψ` of a hyperideal along a surjective `KrasnerMnHom`. -/
@[expose] def map (ψ : KrasnerMnHom G₁ G₂ m n) (hψ : Function.Surjective ψ)
    (A₁ : NaryHyperideal G₁ m n) : NaryHyperideal G₂ m n where
  carrier := ψ '' (A₁ : Set G₁)
  zero_mem' := ⟨0, A₁.zero_mem, ψ.map_zero⟩
  neg_mem' := fun ⟨a, ha, hae⟩ ↦ ⟨-a, A₁.neg_mem ha, hae ▸ ψ.map_neg a⟩
  haddN_mem' := fun {w} hw y hy ↦ by
    choose v hv hvw using hw
    have hwv : ψ ∘ v = w := funext hvw
    rw [← hwv, ψ.mem_haddN_map_iff] at hy
    rcases hy with ⟨z, hz, rfl⟩
    exact ⟨z, A₁.haddN_mem hv hz, rfl⟩
  nmul_mem' := fun {w} ⟨i, a, ha, hai⟩ ↦ by
    obtain ⟨u, rfl⟩ := ψ.surjective_exists hψ w
    let v : Fin n → G₁ := Function.update u i a
    have hcomp : ψ ∘ v = ψ ∘ u := by
      ext j; by_cases hj : j = i
      · subst hj; simp [v, hai]
      · simp [v, Function.update_of_ne hj]
    refine ⟨NaryMul.nmul v,
      A₁.nmul_mem ⟨i, by dsimp only [v]; rw [Function.update_self]; exact ha⟩, ?_⟩
    rw [ψ.map_nmul, hcomp]

/-- Underlying set of `A₁.map ψ hψ`. -/
@[simp] theorem coe_map (ψ : KrasnerMnHom G₁ G₂ m n) (hψ : Function.Surjective ψ)
    (A₁ : NaryHyperideal G₁ m n) :
    ((A₁.map ψ hψ : NaryHyperideal G₂ m n) : Set G₂) = ψ '' (A₁ : Set G₁) := rfl

/-- Membership characterization for `NaryHyperideal.map`. -/
@[simp] theorem mem_map_iff {ψ : KrasnerMnHom G₁ G₂ m n} {hψ : Function.Surjective ψ}
    {A₁ : NaryHyperideal G₁ m n} {y : G₂} : y ∈ A₁.map ψ hψ ↔ ∃ x ∈ A₁, ψ x = y := Iff.rfl

/-- `x ∈ A₁` implies `ψ x ∈ A₁.map ψ hψ`. -/
theorem mem_map_of_mem {ψ : KrasnerMnHom G₁ G₂ m n} (hψ : Function.Surjective ψ)
    {A₁ : NaryHyperideal G₁ m n} {x : G₁} (hx : x ∈ A₁) : ψ x ∈ A₁.map ψ hψ := ⟨x, hx, rfl⟩

/-- Monotonicity of `NaryHyperideal.map`. -/
theorem map_mono (ψ : KrasnerMnHom G₁ G₂ m n) (hψ : Function.Surjective ψ)
    {A₁ B₁ : NaryHyperideal G₁ m n} (h : A₁ ≤ B₁) : A₁.map ψ hψ ≤ B₁.map ψ hψ := by
  rintro y ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩

/-- `A₁ ≤ (A₁.map ψ hψ).comap ψ`. -/
theorem le_comap_map (ψ : KrasnerMnHom G₁ G₂ m n) (hψ : Function.Surjective ψ)
    (A₁ : NaryHyperideal G₁ m n) : A₁ ≤ (A₁.map ψ hψ).comap ψ :=
  fun _ hx ↦ mem_map_of_mem hψ hx

/-- `(A₂.comap ψ).map ψ hψ = A₂` for surjective `ψ`. -/
@[simp] theorem map_comap_eq (ψ : KrasnerMnHom G₁ G₂ m n) (hψ : Function.Surjective ψ)
    (A₂ : NaryHyperideal G₂ m n) : (A₂.comap ψ).map ψ hψ = A₂ := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy; obtain ⟨x, rfl⟩ := hψ y; exact ⟨x, hy, rfl⟩

/-- Pushforward of `⊥` along a surjective `KrasnerMnHom` is `⊥`. -/
@[simp] theorem map_bot (ψ : KrasnerMnHom G₁ G₂ m n) (hψ : Function.Surjective ψ) :
    (⊥ : NaryHyperideal G₁ m n).map ψ hψ = ⊥ := by
  ext y; simp [eq_comm]

/-- Pushforward of `⊤` along a surjective `KrasnerMnHom` is `⊤`. -/
@[simp] theorem map_top (ψ : KrasnerMnHom G₁ G₂ m n) (hψ : Function.Surjective ψ) :
    (⊤ : NaryHyperideal G₁ m n).map ψ hψ = ⊤ := by
  ext y; simp only [mem_map_iff, mem_top, true_and, iff_true]; exact hψ y

end Morphism
end NaryHyperideal

namespace KrasnerMnHom

section Kernel
variable {G₁ G₂ : Type*} {m n : ℕ} [CommKrasnerMnHyperring G₁ m n] [CommKrasnerMnHyperring G₂ m n]

/-- Kernel hyperideal `ψ.ker = {x | ψ x = 0}` of a `KrasnerMnHom`. -/
@[expose] def ker (ψ : KrasnerMnHom G₁ G₂ m n) : NaryHyperideal G₁ m n :=
  NaryHyperideal.comap ψ ⊥

/-- Membership characterization for `KrasnerMnHom.ker`. -/
@[simp] theorem mem_ker {ψ : KrasnerMnHom G₁ G₂ m n} {x : G₁} :
    x ∈ ψ.ker ↔ ψ x = 0 := Iff.rfl

/-- Injectivity of `ψ` is equivalent to `ψ.ker = ⊥`. -/
theorem ker_eq_bot_iff_injective (ψ : KrasnerMnHom G₁ G₂ m n) :
    ψ.ker = ⊥ ↔ Function.Injective ψ := by
  rw [ψ.injective_iff_ker_eq_zero]
  constructor
  · intro h x hx; rw [← NaryHyperideal.mem_bot (m := m) (n := n), ← h, mem_ker]; exact hx
  · intro h; ext x; simp only [mem_ker, NaryHyperideal.mem_bot]
    exact ⟨h x, fun hx ↦ hx ▸ ψ.map_zero⟩

end Kernel
end KrasnerMnHom

namespace NaryHyperideal

section KerLe
variable {G₁ G₂ : Type*} {m n : ℕ} [CommKrasnerMnHyperring G₁ m n] [CommKrasnerMnHyperring G₂ m n]

/-- Every pullback `A₂.comap ψ` contains `ψ.ker`. -/
theorem ker_le_comap (ψ : KrasnerMnHom G₁ G₂ m n) (A₂ : NaryHyperideal G₂ m n) :
    ψ.ker ≤ A₂.comap ψ :=
  comap_mono ψ (bot_le A₂)

/-- When `ψ.ker ≤ A₁`, `ψ x ∈ A₁.map ψ hψ` implies `x ∈ A₁`. -/
theorem mem_of_mem_map_of_ker_le {ψ : KrasnerMnHom G₁ G₂ m n} (hψ : Function.Surjective ψ)
    {A₁ : NaryHyperideal G₁ m n} (hker : ψ.ker ≤ A₁) {x : G₁} (hx : ψ x ∈ A₁.map ψ hψ) :
    x ∈ A₁ := by
  rcases hx with ⟨a, ha, hax⟩
  have h0 : (0 : G₂) ∈ NaryHyperAdd.haddN (ψ ∘ NaryHyper.pairPad (n := m) 0 x (-a)) := by
    rw [NaryHyper.comp_pairPad, ψ.map_zero, ψ.map_neg, ← hax]
    exact CanonicalNaryHypergroup.zero_mem_haddN_neg (m := m) (ψ a)
  rw [ψ.mem_haddN_map_iff] at h0
  rcases h0 with ⟨z, hz, hz0⟩
  have hzA : z ∈ A₁ := hker (KrasnerMnHom.mem_ker.mpr hz0)
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G₁) (m := m)
  let i₀ : Fin m := ⟨0, by omega⟩
  have hrev := CanonicalNaryHypergroup.mem_haddN_rev hz i₀
  have hvec : NaryHyper.revVec i₀ z (fun j ↦ -(NaryHyper.pairPad (n := m) 0 x (-a) j)) =
      NaryHyper.pairPad (n := m) 0 z a := by
    ext k; rcases k with ⟨_ | _ | k, _⟩ <;> simp [i₀, CanonicalNaryHypergroup.neg_neg]
  have hp0 : NaryHyper.pairPad (n := m) 0 x (-a) i₀ = x := by simp [i₀]
  rw [hp0, hvec] at hrev
  exact A₁.haddN_pairPad_mem hzA ha hrev

/-- When `ψ.ker ≤ A₁`, `(A₁.map ψ hψ).comap ψ = A₁`. -/
theorem comap_map_eq_of_ker_le {ψ : KrasnerMnHom G₁ G₂ m n} (hψ : Function.Surjective ψ)
    {A₁ : NaryHyperideal G₁ m n} (hker : ψ.ker ≤ A₁) : (A₁.map ψ hψ).comap ψ = A₁ :=
  le_antisymm (fun _ hx ↦ mem_of_mem_map_of_ker_le hψ hker hx) (le_comap_map ψ hψ A₁)

/-- When `ψ.ker ≤ A₁`, `A₁ ≠ ⊤` implies `A₁.map ψ hψ ≠ ⊤`. -/
theorem map_ne_top_of_ker_le {ψ : KrasnerMnHom G₁ G₂ m n} (hψ : Function.Surjective ψ)
    {A₁ : NaryHyperideal G₁ m n} (hker : ψ.ker ≤ A₁) (hA₁ : A₁ ≠ ⊤) : A₁.map ψ hψ ≠ ⊤ := by
  rw [ne_top_iff_one_notMem] at hA₁ ⊢
  intro h1
  rw [← ψ.map_one] at h1
  exact hA₁ (mem_of_mem_map_of_ker_le hψ hker h1)

end KerLe
end NaryHyperideal

/-! ### Section 3: Hyperideal Expansions (`HyperidealExpansion`) -/

/-- A hyperideal expansion `δ` on a commutative Krasner `(m, n)`-hyperring `G`: an extensive
(`A ≤ δ A`) and monotone (`A ≤ B → δ A ≤ δ B`) endomap on `NaryHyperideal G m n`. -/
@[ext] structure HyperidealExpansion (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] where
  /-- Underlying endomap on `NaryHyperideal G m n`. -/
  toFun : NaryHyperideal G m n → NaryHyperideal G m n
  /-- Extensiveness: `A ≤ toFun A`. -/
  le_apply' : ∀ A : NaryHyperideal G m n, A ≤ toFun A
  /-- Monotonicity: `A ≤ B → toFun A ≤ toFun B`. -/
  mono' : ∀ {A B : NaryHyperideal G m n}, A ≤ B → toFun A ≤ toFun B

namespace HyperidealExpansion

section FunLikeAPI
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- `FunLike` coercion for `HyperidealExpansion`. -/
instance instFunLike :
    FunLike (HyperidealExpansion G m n) (NaryHyperideal G m n) (NaryHyperideal G m n) where
  coe δ := δ.toFun
  coe_injective δ₁ δ₂ h := by cases δ₁; cases δ₂; congr

/-- Pointwise partial order on `HyperidealExpansion G m n` (`δ ≤ γ ↔ ∀ A, δ A ≤ γ A`). -/
instance instPartialOrder : PartialOrder (HyperidealExpansion G m n) where
  le δ γ := ∀ A : NaryHyperideal G m n, δ A ≤ γ A
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ A := (h₁ A).trans (h₂ A)
  le_antisymm _ _ h₁ h₂ := DFunLike.ext _ _ fun A ↦ le_antisymm (h₁ A) (h₂ A)

/-- Pointwise order characterization for `HyperidealExpansion G m n`. -/
theorem le_iff {δ γ : HyperidealExpansion G m n} :
    δ ≤ γ ↔ ∀ A : NaryHyperideal G m n, δ A ≤ γ A :=
  Iff.rfl

/-- Extensiveness of a hyperideal expansion: `A ≤ δ A`. -/
theorem le_apply (δ : HyperidealExpansion G m n) (A : NaryHyperideal G m n) : A ≤ δ A :=
  δ.le_apply' A

/-- Monotonicity of a hyperideal expansion: `A ≤ B → δ A ≤ δ B`. -/
theorem mono (δ : HyperidealExpansion G m n) {A B : NaryHyperideal G m n} (h : A ≤ B) :
    δ A ≤ δ B := δ.mono' h

/-- Evaluation of `HyperidealExpansion.mk`. -/
@[simp] theorem coe_mk (f : NaryHyperideal G m n → NaryHyperideal G m n) (hle) (hmono) :
    ((⟨f, hle, hmono⟩ : HyperidealExpansion G m n) :
      NaryHyperideal G m n → NaryHyperideal G m n) = f :=
  rfl

/-- Applying a hyperideal expansion to `⊤` always yields `⊤`. -/
@[simp] theorem apply_top (δ : HyperidealExpansion G m n) : δ ⊤ = ⊤ :=
  le_antisymm (NaryHyperideal.le_top _) (δ.le_apply ⊤)

/-- Sub-multiplicativity on binary meets: `δ (A ⊓ B) ≤ δ A ⊓ δ B`. -/
theorem apply_inf_le (δ : HyperidealExpansion G m n) (A B : NaryHyperideal G m n) :
    δ (A ⊓ B) ≤ δ A ⊓ δ B :=
  le_inf (δ.mono inf_le_left) (δ.mono inf_le_right)

/-- Sub-multiplicativity on arbitrary infima: `δ (⨅ i, A i) ≤ ⨅ i, δ (A i)`. -/
theorem apply_iInf_le {ι : Sort*} (δ : HyperidealExpansion G m n)
    (A : ι → NaryHyperideal G m n) : δ (⨅ i, A i) ≤ ⨅ i, δ (A i) :=
  le_iInf fun i ↦ δ.mono (iInf_le A i)

/-- Join comparison: `δ A ⊔ δ B ≤ δ (A ⊔ B)`. -/
theorem sup_apply_le (δ : HyperidealExpansion G m n) (A B : NaryHyperideal G m n) :
    δ A ⊔ δ B ≤ δ (A ⊔ B) :=
  sup_le (δ.mono le_sup_left) (δ.mono le_sup_right)

end FunLikeAPI

/-- The identity expansion `δ₀(A) = A`. -/
@[expose] def id (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    HyperidealExpansion G m n where
  toFun A := A
  le_apply' _ := le_rfl
  mono' h := h

/-- The top (constant `⊤`) expansion `δ_G(A) = ⊤`. -/
@[expose] def top (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    HyperidealExpansion G m n where
  toFun _ := ⊤
  le_apply' _ := NaryHyperideal.le_top _
  mono' _ := le_rfl

/-- The maximal-ideal intersection expansion `δ_M(A) = ⋂ {M | A ≤ M ∧ M.IsMaximal}`. -/
@[expose] def maxInter (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    HyperidealExpansion G m n where
  toFun A := sInf {M : NaryHyperideal G m n | A ≤ M ∧ M.IsMaximal}
  le_apply' _ := le_sInf fun _ hM ↦ hM.1
  mono' hAB := sInf_le_sInf fun _ hM ↦ ⟨hAB.trans hM.1, hM.2⟩

section Basic
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Evaluation of `HyperidealExpansion.id`. -/
@[simp] theorem id_apply (A : NaryHyperideal G m n) : HyperidealExpansion.id G m n A = A := rfl

/-- `HyperidealExpansion.id` is the least hyperideal expansion. -/
theorem id_le (δ : HyperidealExpansion G m n) : HyperidealExpansion.id G m n ≤ δ :=
  fun A ↦ δ.le_apply A

/-- Evaluation of `HyperidealExpansion.top`. -/
@[simp] theorem top_apply (A : NaryHyperideal G m n) : HyperidealExpansion.top G m n A = ⊤ := rfl

/-- Every hyperideal expansion lies below `HyperidealExpansion.top`. -/
theorem le_top_expansion (δ : HyperidealExpansion G m n) : δ ≤ HyperidealExpansion.top G m n :=
  fun _ ↦ NaryHyperideal.le_top _

/-- Membership characterization for `HyperidealExpansion.maxInter`. -/
@[simp] theorem mem_maxInter_iff {A : NaryHyperideal G m n} {x : G} :
    x ∈ maxInter G m n A ↔ ∀ M : NaryHyperideal G m n, A ≤ M → M.IsMaximal → x ∈ M := by
  change x ∈ sInf {M : NaryHyperideal G m n | A ≤ M ∧ M.IsMaximal} ↔ _
  simp only [NaryHyperideal.mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- Evaluating `maxInter` at `⊥` recovers the Jacobson radical `NaryHyperideal.jacobson G m n`. -/
@[simp] theorem maxInter_bot : maxInter G m n ⊥ = NaryHyperideal.jacobson G m n := by
  ext x; simp

/-- The colon hyperideal expansion `I ↦ I.colonSet R` for a fixed subset `R : Set G`. -/
@[expose] def colon (R : Set G) : HyperidealExpansion G m n where
  toFun A := A.colonSet R
  le_apply' A := A.le_colonSet R
  mono' h := NaryHyperideal.colonSet_mono h R

/-- Evaluation of `HyperidealExpansion.colon`. -/
@[simp] theorem colon_apply (R : Set G) (A : NaryHyperideal G m n) :
    colon (m := m) (n := n) R A = A.colonSet R := rfl

/-- Composition `δ.comp γ` of two hyperideal expansions (`A ↦ δ (γ A)`). -/
@[expose] def comp (δ γ : HyperidealExpansion G m n) : HyperidealExpansion G m n where
  toFun A := δ (γ A)
  le_apply' A := (γ.le_apply A).trans (δ.le_apply (γ A))
  mono' h := δ.mono (γ.mono h)

/-- Evaluation of `HyperidealExpansion.comp`. -/
@[simp] theorem comp_apply (δ γ : HyperidealExpansion G m n) (A : NaryHyperideal G m n) :
    δ.comp γ A = δ (γ A) := rfl

/-- Right identity law for expansion composition. -/
@[simp] theorem comp_id (δ : HyperidealExpansion G m n) :
    δ.comp (HyperidealExpansion.id G m n) = δ :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Left identity law for expansion composition. -/
@[simp] theorem id_comp (δ : HyperidealExpansion G m n) :
    (HyperidealExpansion.id G m n).comp δ = δ :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Associativity of expansion composition. -/
theorem comp_assoc (ε γ δ : HyperidealExpansion G m n) :
    (ε.comp γ).comp δ = ε.comp (γ.comp δ) :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- `δ A ≤ (δ.comp γ) A`. -/
theorem le_comp_left (δ γ : HyperidealExpansion G m n) (A : NaryHyperideal G m n) :
    δ A ≤ δ.comp γ A := δ.mono (γ.le_apply A)

/-- `γ A ≤ (δ.comp γ) A`. -/
theorem le_comp_right (δ γ : HyperidealExpansion G m n) (A : NaryHyperideal G m n) :
    γ A ≤ δ.comp γ A := δ.le_apply (γ A)

/-- Pointwise order comparison `δ ≤ δ.comp γ`. -/
theorem le_comp_self_left (δ γ : HyperidealExpansion G m n) : δ ≤ δ.comp γ :=
  fun A ↦ δ.le_comp_left γ A

/-- Pointwise order comparison `γ ≤ δ.comp γ`. -/
theorem le_comp_self_right (δ γ : HyperidealExpansion G m n) : γ ≤ δ.comp γ :=
  fun A ↦ δ.le_comp_right γ A

/-- Right absorption of `top` under expansion composition. -/
@[simp] theorem comp_top (δ : HyperidealExpansion G m n) :
    δ.comp (HyperidealExpansion.top G m n) = HyperidealExpansion.top G m n :=
  DFunLike.ext _ _ fun _ ↦ δ.apply_top

/-- Left absorption of `top` under expansion composition. -/
@[simp] theorem top_comp (δ : HyperidealExpansion G m n) :
    (HyperidealExpansion.top G m n).comp δ = HyperidealExpansion.top G m n :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- A hyperideal expansion `δ` is intersection-preserving if `δ (A ⊓ B) = δ A ⊓ δ B` for all
hyperideals `A` and `B`. -/
@[expose] def IsIntersectionPreserving (δ : HyperidealExpansion G m n) : Prop :=
  ∀ A B : NaryHyperideal G m n, δ (A ⊓ B) = δ A ⊓ δ B

/-- Characterization of `HyperidealExpansion.IsIntersectionPreserving`. -/
theorem isIntersectionPreserving_iff {δ : HyperidealExpansion G m n} :
    δ.IsIntersectionPreserving ↔ ∀ A B : NaryHyperideal G m n, δ (A ⊓ B) = δ A ⊓ δ B :=
  Iff.rfl

/-- An intersection-preserving expansion distributes over binary meets. -/
theorem IsIntersectionPreserving.map_inf {δ : HyperidealExpansion G m n}
    (hδ : δ.IsIntersectionPreserving) (A B : NaryHyperideal G m n) :
    δ (A ⊓ B) = δ A ⊓ δ B :=
  hδ A B

/-- The identity expansion preserves binary intersections. -/
theorem isIntersectionPreserving_id :
    (HyperidealExpansion.id G m n).IsIntersectionPreserving :=
  fun _ _ ↦ rfl

/-- The top expansion preserves binary intersections. -/
theorem isIntersectionPreserving_top :
    (HyperidealExpansion.top G m n).IsIntersectionPreserving :=
  fun _ _ ↦ by simp

/-- Composition preserves `IsIntersectionPreserving`. -/
theorem IsIntersectionPreserving.comp {δ γ : HyperidealExpansion G m n}
    (hδ : δ.IsIntersectionPreserving) (hγ : γ.IsIntersectionPreserving) :
    (δ.comp γ).IsIntersectionPreserving :=
  fun A B ↦ by simp [hγ A B, hδ (γ A) (γ B)]

/-- Every colon expansion preserves binary intersections. -/
theorem IsIntersectionPreserving.colon (R : Set G) :
    (HyperidealExpansion.colon (m := m) (n := n) R).IsIntersectionPreserving :=
  fun A B ↦ NaryHyperideal.colonSet_inf A B R

private theorem iInf_fin_succ {α : Type*} [CompleteLattice α] {r : ℕ} (f : Fin (r + 1) → α) :
    ⨅ i, f i = f 0 ⊓ ⨅ j : Fin r, f j.succ :=
  le_antisymm
    (le_inf (iInf_le f 0) (le_iInf fun j ↦ iInf_le f j.succ))
    (le_iInf fun i ↦ Fin.cases inf_le_left (fun j ↦ inf_le_right.trans (iInf_le _ j)) i)

/-- An intersection-preserving expansion commutes with every nonempty `Fin`-indexed infimum of
hyperideals. -/
theorem IsIntersectionPreserving.map_iInf_fin {δ : HyperidealExpansion G m n}
    (hδ : δ.IsIntersectionPreserving) {k : ℕ} (hk : 1 ≤ k) (A : Fin k → NaryHyperideal G m n) :
    δ (⨅ i, A i) = ⨅ i, δ (A i) := by
  induction k with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      have h1 : ∀ f : Fin 1 → NaryHyperideal G m n, (⨅ i, f i) = f 0 := fun f ↦
        le_antisymm (iInf_le f 0) (le_iInf fun i ↦ by rw [Fin.eq_zero i])
      rw [h1 A, h1 (fun i ↦ δ (A i))]
    | succ s =>
      rw [iInf_fin_succ A, iInf_fin_succ (fun i ↦ δ (A i)), hδ,
        ih (Nat.succ_le_succ (Nat.zero_le s))]

/-- An intersection-preserving expansion commutes with every nonempty `Finset`-indexed infimum of
hyperideals. -/
theorem IsIntersectionPreserving.map_biInf_finset {α : Type*} {δ : HyperidealExpansion G m n}
    (hδ : δ.IsIntersectionPreserving) {s : Finset α} (hs : s.Nonempty)
    (A : α → NaryHyperideal G m n) : δ (⨅ a ∈ s, A a) = ⨅ a ∈ s, δ (A a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (hs.ne_empty rfl).elim
  | @insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    · have hsplit : ∀ f : α → NaryHyperideal G m n,
          (⨅ x ∈ insert a t, f x) = f a ⊓ ⨅ x ∈ t, f x := fun f ↦ by
        simp [Finset.mem_insert, iInf_or, iInf_inf_eq]
      rw [hsplit A, hsplit (fun x ↦ δ (A x)), hδ, ih ht]

end Basic

section CompatHom
variable {G₁ G₂ G₃ : Type*} {m n : ℕ}
  [CommKrasnerMnHyperring G₁ m n] [CommKrasnerMnHyperring G₂ m n] [CommKrasnerMnHyperring G₃ m n]

/-- Compatibility (`δγ`-homomorphism) of `ψ : KrasnerMnHom G₁ G₂ m n` with expansions `δ` and `γ`:
`δ (A₂.comap ψ) = (γ A₂).comap ψ` for every hyperideal `A₂` of `G₂`. -/
@[expose] def IsCompatHom (δ : HyperidealExpansion G₁ m n) (γ : HyperidealExpansion G₂ m n)
    (ψ : KrasnerMnHom G₁ G₂ m n) : Prop :=
  ∀ A₂ : NaryHyperideal G₂ m n, δ (A₂.comap ψ) = (γ A₂).comap ψ

/-- Definitional unfolding of `HyperidealExpansion.IsCompatHom`. -/
lemma isCompatHom_def (δ : HyperidealExpansion G₁ m n) (γ : HyperidealExpansion G₂ m n)
    (ψ : KrasnerMnHom G₁ G₂ m n) :
    IsCompatHom δ γ ψ = ∀ A₂ : NaryHyperideal G₂ m n, δ (A₂.comap ψ) = (γ A₂).comap ψ := rfl

/-- Characterization of `HyperidealExpansion.IsCompatHom`. -/
theorem isCompatHom_iff {δ : HyperidealExpansion G₁ m n} {γ : HyperidealExpansion G₂ m n}
    {ψ : KrasnerMnHom G₁ G₂ m n} :
    IsCompatHom δ γ ψ ↔ ∀ A₂ : NaryHyperideal G₂ m n, δ (A₂.comap ψ) = (γ A₂).comap ψ :=
  Iff.rfl

/-- For any surjective `δγ`-homomorphism `ψ` and hyperideal `A₁` containing `ψ.ker`,
`γ (A₁.map ψ hψ) = (δ A₁).map ψ hψ`. -/
theorem IsCompatHom.map_eq {δ : HyperidealExpansion G₁ m n} {γ : HyperidealExpansion G₂ m n}
    {ψ : KrasnerMnHom G₁ G₂ m n} (hcompat : IsCompatHom δ γ ψ) (hψ : Function.Surjective ψ)
    {A₁ : NaryHyperideal G₁ m n} (hker : ψ.ker ≤ A₁) :
    γ (A₁.map ψ hψ) = (δ A₁).map ψ hψ := by
  have h1 : (γ (A₁.map ψ hψ)).comap ψ = δ A₁ := by
    rw [← hcompat (A₁.map ψ hψ), NaryHyperideal.comap_map_eq_of_ker_le hψ hker]
  rw [← NaryHyperideal.map_comap_eq ψ hψ (γ (A₁.map ψ hψ)), h1]

/-- Any `KrasnerMnHom` is compatible with the identity expansions. -/
theorem isCompatHom_id (ψ : KrasnerMnHom G₁ G₂ m n) :
    IsCompatHom (HyperidealExpansion.id G₁ m n) (HyperidealExpansion.id G₂ m n) ψ :=
  fun _ ↦ rfl

/-- Any `KrasnerMnHom` is compatible with the top expansions. -/
theorem isCompatHom_top (ψ : KrasnerMnHom G₁ G₂ m n) :
    IsCompatHom (HyperidealExpansion.top G₁ m n) (HyperidealExpansion.top G₂ m n) ψ :=
  fun _ ↦ (NaryHyperideal.comap_top ψ).symm

/-- The identity homomorphism is compatible with any expansion `δ`. -/
theorem isCompatHom_idHom (δ : HyperidealExpansion G₁ m n) :
    IsCompatHom δ δ (KrasnerMnHom.id G₁ m n) :=
  fun _ ↦ rfl

/-- Composition of compatible homomorphisms is compatible. -/
theorem IsCompatHom.comp_hom {ψ₂ : KrasnerMnHom G₂ G₃ m n} {ψ₁ : KrasnerMnHom G₁ G₂ m n}
    {δ₁ : HyperidealExpansion G₁ m n} {δ₂ : HyperidealExpansion G₂ m n}
    {δ₃ : HyperidealExpansion G₃ m n}
    (h₂ : IsCompatHom δ₂ δ₃ ψ₂) (h₁ : IsCompatHom δ₁ δ₂ ψ₁) :
    IsCompatHom δ₁ δ₃ (ψ₂.comp ψ₁) := fun A₃ ↦ by
  rw [NaryHyperideal.comap_comp, h₁, h₂, ← NaryHyperideal.comap_comp]

/-- `IsCompatHom` is closed under composition of expansions. -/
theorem IsCompatHom.comp_expansion {ψ : KrasnerMnHom G₁ G₂ m n}
    {δ₁ δ₂ : HyperidealExpansion G₁ m n} {γ₁ γ₂ : HyperidealExpansion G₂ m n}
    (h₁ : IsCompatHom δ₁ γ₁ ψ) (h₂ : IsCompatHom δ₂ γ₂ ψ) :
    IsCompatHom (δ₁.comp δ₂) (γ₁.comp γ₂) ψ := fun A₂ ↦ by
  simp only [comp_apply, h₂ A₂, h₁ (γ₂ A₂)]

/-- A surjective homomorphism `ψ` is `δγ`-compatible if and only if it intertwines `δ` and `γ` on
pushforwards of hyperideals containing `ψ.ker`. -/
theorem isCompatHom_iff_map_eq_of_surjective {ψ : KrasnerMnHom G₁ G₂ m n}
    (hψ : Function.Surjective ψ)
    {δ : HyperidealExpansion G₁ m n} {γ : HyperidealExpansion G₂ m n} :
    IsCompatHom δ γ ψ ↔
      ∀ A₁ : NaryHyperideal G₁ m n, ψ.ker ≤ A₁ → γ (A₁.map ψ hψ) = (δ A₁).map ψ hψ := by
  refine ⟨fun hcompat _ hker ↦ hcompat.map_eq hψ hker, fun hmap A₂ ↦ ?_⟩
  have hker : ψ.ker ≤ A₂.comap ψ := NaryHyperideal.ker_le_comap ψ A₂
  have hkerδ : ψ.ker ≤ δ (A₂.comap ψ) := hker.trans (δ.le_apply _)
  have hγ : γ A₂ = (δ (A₂.comap ψ)).map ψ hψ := by
    simpa only [NaryHyperideal.map_comap_eq ψ hψ A₂] using hmap (A₂.comap ψ) hker
  rw [hγ, NaryHyperideal.comap_map_eq_of_ker_le hψ hkerδ]

end CompatHom
end HyperidealExpansion

/-! ### Section 4: `n`-ary `J`-Hyperideals (`NaryHyperideal.IsJHyperideal`) -/

namespace NaryHyperideal

section JHyperideal
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- A proper hyperideal `A` is an `n`-ary `J`-hyperideal if whenever `nmul v ∈ A` and
`v i ∉ jacobson G m n` for some `i`, the cofactor `nmul (Function.update v i 1)` lies in `A`. -/
@[expose] def IsJHyperideal (A : NaryHyperideal G m n) : Prop :=
  A ≠ ⊤ ∧
    ∀ v : Fin n → G, NaryMul.nmul v ∈ A →
      ∀ i : Fin n, v i ∉ jacobson G m n → NaryMul.nmul (Function.update v i 1) ∈ A

/-- Definitional unfolding of `NaryHyperideal.IsJHyperideal`. -/
lemma isJHyperideal_def (A : NaryHyperideal G m n) :
    A.IsJHyperideal = (A ≠ ⊤ ∧ ∀ v : Fin n → G, NaryMul.nmul v ∈ A →
      ∀ i : Fin n, v i ∉ jacobson G m n → NaryMul.nmul (Function.update v i 1) ∈ A) := rfl

/-- Properness of an `n`-ary `J`-hyperideal. -/
theorem IsJHyperideal.ne_top {A : NaryHyperideal G m n} (hA : A.IsJHyperideal) : A ≠ ⊤ := hA.1

/-- Binary characterization of `n`-ary `J`-hyperideals via `nmulBin`. -/
theorem isJHyperideal_iff_nmulBin {A : NaryHyperideal G m n} :
    A.IsJHyperideal ↔
      A ≠ ⊤ ∧
        ∀ x y : G, CommKrasnerMnHyperring.nmulBin (n := n) x y ∈ A →
          x ∉ jacobson G m n → y ∈ A := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₀ : Fin n := ⟨0, by omega⟩
  constructor
  · rintro ⟨hA, hJ⟩
    refine ⟨hA, fun x y hxy hx ↦ ?_⟩
    rw [CommKrasnerMnHyperring.nmulBin_def] at hxy
    have hres := hJ _ hxy i₀ (by simpa [i₀] using hx)
    have hpad : Function.update (NaryHyper.pairPad (n := n) 1 x y) i₀ 1 =
        NaryHyper.singlePad (n := n) 1 y ∘ Equiv.swap i₀ ⟨1, by omega⟩ := by
      ext k; have := k.isLt; simp only [Function.update_apply, NaryHyper.pairPad_apply,
        Function.comp_apply, NaryHyper.singlePad_apply, Equiv.swap_apply_def, Fin.ext_iff, i₀]
      split_ifs <;> simp_all
    rw [hpad, CommNarySemigroup.nmul_swap, NaryMonoidWithZero.nmul_one_pad] at hres
    exact hres
  · rintro ⟨hA, hbin⟩
    refine ⟨hA, fun v hv i hvi ↦ hbin (v i) _ ?_ hvi⟩
    rwa [← nmul_eq_nmulBin_update v i]

/-- Every `n`-ary `J`-hyperideal is contained in the Jacobson radical `jacobson G m n`. -/
theorem IsJHyperideal.le_jacobson {A : NaryHyperideal G m n} (hA : A.IsJHyperideal) :
    A ≤ jacobson G m n := by
  intro a ha
  by_contra hnot
  have h1 : (1 : G) ∈ A := (isJHyperideal_iff_nmulBin.mp hA).2 a 1
    (by simpa using ha) hnot
  exact hA.ne_top (eq_top_iff_one_mem.mpr h1)

end JHyperideal
end NaryHyperideal

/-! ### Section 5: Nontrivial Witnesses -/

section Witnesses

private lemma zmod4_span_two_isMaximal : (Ideal.span {(2 : ZMod 4)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J x _hIJ hx hxJ ↦ ?_⟩
  · rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨c, hc⟩
    fin_cases c <;> cases hc
  · rw [Ideal.mem_span_singleton] at hx
    fin_cases x
    · exact absurd ⟨0, rfl⟩ hx
    · exact hxJ
    · exact absurd ⟨1, rfl⟩ hx
    · have h1 : (1 : ZMod 4) = (3 : ZMod 4) • (3 : ZMod 4) := rfl
      rw [h1]
      exact J.smul_mem 3 hxJ

/-- Nontrivial witness separating `J`-hyperideals from prime hyperideals: in
`DiscreteHyper (ZMod 4)`, the zero hyperideal `⊥` is an `n`-ary `J`-hyperideal that is not
`n`-ary prime. -/
theorem exists_isJHyperideal_not_isPrime (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (A : NaryHyperideal G m n),
      A.IsJHyperideal ∧ ¬ A.IsPrime := by
  let M₀ : NaryHyperideal (DiscreteHyper (ZMod 4)) m n :=
    (DiscreteHyper.idealOrderIso (ZMod 4) m n).symm (Ideal.span {(2 : ZMod 4)})
  have hM₀ : M₀.IsMaximal := by
    rw [DiscreteHyper.idealOrderIso_isMaximal_iff, OrderIso.apply_symm_apply]
    exact zmod4_span_two_isMaximal
  have hM₀_le_jac : M₀ ≤ NaryHyperideal.jacobson (DiscreteHyper (ZMod 4)) m n := by
    intro ⟨z⟩ hzM₀
    rw [NaryHyperideal.mem_jacobson_iff]
    intro M hM
    have hM_eq : M = M₀ := by
      have h1M : (⟨1⟩ : DiscreteHyper (ZMod 4)) ∉ M :=
        fun h1 ↦ hM.ne_top (NaryHyperideal.eq_top_iff_one_mem.mpr h1)
      have h3M : (⟨3⟩ : DiscreteHyper (ZMod 4)) ∉ M := fun h3 ↦ by
        have h1 : (⟨1⟩ : DiscreteHyper (ZMod 4)) ∈ M := by
          change ((⟨3⟩ : DiscreteHyper (ZMod 4)) * ⟨3⟩) ∈ M
          rw [← DiscreteHyper.nmulBin_eq (n := n)]
          exact NaryHyperideal.nmulBin_mem_left h3 ⟨3⟩
        exact h1M h1
      have h2M : (⟨2⟩ : DiscreteHyper (ZMod 4)) ∈ M := by
        by_contra h2
        have hle : M ≤ M₀ := fun ⟨w⟩ hwM ↦ by
          fin_cases w
          · exact M₀.zero_mem
          · exact absurd hwM h1M
          · exact absurd hwM h2
          · exact absurd hwM h3M
        have heq := hM.eq_of_le hle hM₀.ne_top
        exact h2 (heq ▸ (DiscreteHyper.mem_idealOrderIso_symm (ZMod 4) m n).mpr
          (Ideal.subset_span (Set.mem_singleton (2 : ZMod 4))))
      have hle : M₀ ≤ M := by
        intro ⟨w⟩ hw
        have hw' : w ∈ Ideal.span {(2 : ZMod 4)} :=
          (DiscreteHyper.mem_idealOrderIso_symm (ZMod 4) m n).mp hw
        rw [Ideal.mem_span_singleton] at hw'
        rcases hw' with ⟨c, rfl⟩
        have hmul : (⟨2 * c⟩ : DiscreteHyper (ZMod 4)) =
            CommKrasnerMnHyperring.nmulBin (n := n) ⟨2⟩ ⟨c⟩ := by
          rw [DiscreteHyper.nmulBin_eq]; rfl
        rw [hmul]
        exact NaryHyperideal.nmulBin_mem_left h2M ⟨c⟩
      exact hM₀.eq_of_le hle hM.ne_top
    exact hM_eq ▸ hzM₀
  have hnt : Nontrivial (DiscreteHyper (ZMod 4)) :=
    ⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases congrArg DiscreteHyper.val h⟩
  refine ⟨DiscreteHyper (ZMod 4), inferInstance, ⊥, ?_, ?_⟩
  · rw [NaryHyperideal.isJHyperideal_iff_nmulBin]
    refine ⟨(NaryHyperideal.bot_ne_top_iff_nontrivial).mpr hnt, fun ⟨x⟩ ⟨y⟩ hxy hx ↦ ?_⟩
    have hxM₀ : (⟨x⟩ : DiscreteHyper (ZMod 4)) ∉ M₀ :=
      fun h ↦ hx (hM₀_le_jac h)
    have hxn2 : x ∉ Ideal.span {(2 : ZMod 4)} := by
      simpa [M₀] using hxM₀
    rw [NaryHyperideal.mem_bot, DiscreteHyper.nmulBin_eq] at hxy
    rw [NaryHyperideal.mem_bot]
    have hxy0 : x * y = 0 := congrArg DiscreteHyper.val hxy
    apply DiscreteHyper.ext
    change y = 0
    fin_cases x
    · exact absurd (Ideal.zero_mem _) hxn2
    · fin_cases y <;> cases hxy0; rfl
    · exact absurd (Ideal.subset_span (Set.mem_singleton (2 : ZMod 4))) hxn2
    · fin_cases y <;> cases hxy0; rfl
  · rw [NaryHyperideal.isPrime_iff_nmulBin]
    rintro ⟨_, hbin⟩
    have h22 : CommKrasnerMnHyperring.nmulBin (n := n) (⟨2⟩ : DiscreteHyper (ZMod 4)) ⟨2⟩ ∈
        (⊥ : NaryHyperideal (DiscreteHyper (ZMod 4)) m n) := by
      rw [NaryHyperideal.mem_bot, DiscreteHyper.nmulBin_eq]
      exact DiscreteHyper.ext rfl
    rcases hbin ⟨2⟩ ⟨2⟩ h22 with h | h <;>
      · rw [NaryHyperideal.mem_bot] at h
        have hv : (2 : ZMod 4) = 0 := congrArg DiscreteHyper.val h
        cases hv

private noncomputable def iccUnitHalfIdeal (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    @NaryHyperideal (IccUnit 1) m n
      (@IccUnit.instCommKrasnerMnHyperring m n _ _).toCanonicalNaryHypergroup
      (@IccUnit.instCommKrasnerMnHyperring m n _ _).toNaryMul :=
  let _ : CommKrasnerMnHyperring (IccUnit 1) m n := IccUnit.instCommKrasnerMnHyperring
  NaryHyperideal.ofBinary {p : IccUnit 1 | p.val ≤ 1 / 2}
    (by simp) (fun {p} hp ↦ hp)
    (fun {p q} hp hq z hz ↦ by
      change z ∈ @NaryHyperAdd.haddN (IccUnit 1) m IccUnit.instNaryHyperAdd _ at hz
      rw [IccUnit.haddN_eq] at hz
      suffices hlist : ∀ l : List (IccUnit 1), (∀ u ∈ l, u.val ≤ 1 / 2) →
          ∀ w ∈ @haddList (IccUnit 1) IccUnit.instHyperAdd IccUnit.instZero l, w.val ≤ 1 / 2 from
        hlist _ (fun u hu ↦ by
          rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
          simp only [NaryHyper.pairPad_apply]; split_ifs
          · exact hp
          · exact hq
          · simp) z hz
      intro l hl; induction l with
      | nil =>
        intro w hw
        rw [@haddList_nil (IccUnit 1) IccUnit.instHyperAdd IccUnit.instZero,
          Set.mem_singleton_iff] at hw
        rw [hw]; simp
      | cons u us ih =>
        intro w hw
        rw [Polygroup.haddList_cons, mem_haddLeft_iff] at hw
        rcases hw with ⟨b, hb, hwb⟩
        have hu : u.val ≤ 1 / 2 := hl u (by simp)
        have hbus : b.val ≤ 1 / 2 := ih (fun v hv ↦ hl v (by simp [hv])) b hb
        rw [IccUnit.mem_hadd_iff] at hwb
        rcases hwb with ⟨_, hle⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
        · exact hle.trans hu
        · exact hbus
        · exact hu)
    (fun r {p} hp ↦ by
      change (CommKrasnerMnHyperring.nmulBin (n := n) r p).val ≤ 1 / 2
      rw [IccUnit.nmulBin_eq, IccUnit.val_mul_one]
      exact (mul_le_of_le_one_left p.nonneg r.le_bound).trans hp)

private lemma mem_iccUnitHalfIdeal {m n : ℕ} [m.AtLeastTwo] [n.AtLeastTwo] {p : IccUnit 1} :
    p ∈ iccUnitHalfIdeal m n ↔ p.val ≤ 1 / 2 := Iff.rfl

/-- Nontrivial multivalued witness for `HyperidealExpansion`: on `IccUnit 1`, the colon expansion
at `1/2` is strictly between `id` and `top`. -/
theorem exists_nontrivial_hyperidealExpansion (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (δ : HyperidealExpansion G m n),
      δ ≠ HyperidealExpansion.id G m n ∧ δ ≠ HyperidealExpansion.top G m n := by
  let _ : CommKrasnerMnHyperring (IccUnit 1) m n := IccUnit.instCommKrasnerMnHyperring
  let p₀ : IccUnit 1 := IccUnit.ofReal 1 (1 / 2) (by norm_num) (by norm_num)
  let δ : HyperidealExpansion (IccUnit 1) m n := HyperidealExpansion.colon {p₀}
  let A : NaryHyperideal (IccUnit 1) m n := iccUnitHalfIdeal m n
  refine ⟨IccUnit 1, inferInstance, δ, ?_, ?_⟩
  · intro hid
    have htop : δ A = A := by rw [hid]; rfl
    have h1 : (1 : IccUnit 1) ∈ δ A := by
      rw [HyperidealExpansion.colon_apply, NaryHyperideal.mem_colonSet_singleton,
        IccUnit.nmulBin_eq, mul_one, mem_iccUnitHalfIdeal]
      norm_num [p₀]
    rw [htop, mem_iccUnitHalfIdeal, IccUnit.val_one] at h1
    norm_num at h1
  · intro htop
    have hbot : δ ⊥ = ⊤ := by rw [htop]; rfl
    have hp₀ : p₀ ∈ δ ⊥ := hbot ▸ NaryHyperideal.mem_top p₀
    rw [HyperidealExpansion.colon_apply, NaryHyperideal.mem_colonSet_singleton,
      NaryHyperideal.mem_bot, IccUnit.nmulBin_eq] at hp₀
    have h0 : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 0 := congrArg IccUnit.val hp₀
    norm_num at h0

/-- Nontrivial multivalued witness for `NaryHyperideal.colonElem`: on `IccUnit 1`, the hyperideal
`A = [0, 1/2]` and element `a = 2/3` yield `A.colonElem a ≠ A` and `A.colonElem a ≠ ⊤` (since
`3/4 ∈ A.colonElem a \ A` and `1 ∉ A.colonElem a`). -/
theorem exists_nontrivial_colonElem (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (A : NaryHyperideal G m n) (a : G),
      (∃ v : Fin m → G, (@NaryHyperAdd.haddN G m _ v).Nontrivial) ∧
        A.colonElem a ≠ A ∧ A.colonElem a ≠ ⊤ := by
  let _ : CommKrasnerMnHyperring (IccUnit 1) m n := IccUnit.instCommKrasnerMnHyperring
  let A : NaryHyperideal (IccUnit 1) m n := iccUnitHalfIdeal m n
  let a : IccUnit 1 := IccUnit.ofReal 1 (2 / 3) (by norm_num) (by norm_num)
  let x : IccUnit 1 := IccUnit.ofReal 1 (3 / 4) (by norm_num) (by norm_num)
  refine ⟨IccUnit 1, inferInstance, A, a, ⟨_, IccUnit.nontrivial_haddN_const_one⟩, ?_, ?_⟩
  · intro heq
    have hx : x ∈ A.colonElem a := by
      rw [NaryHyperideal.mem_colonElem, IccUnit.nmulBin_eq, mem_iccUnitHalfIdeal,
        IccUnit.val_mul_one]
      norm_num [x, a]
    rw [heq, mem_iccUnitHalfIdeal] at hx
    norm_num [x] at hx
  · rw [NaryHyperideal.colonElem_ne_top_iff, mem_iccUnitHalfIdeal]
    norm_num [a]

end Witnesses
end NaryHyper

end
