module

public import PaperLib.Order.Pseudocomplemented.PPMorphism
public import Mathlib.Order.PrimeIdeal

import Mathlib.Order.PrimeSeparator

/-!
# Prime Filter Spectrum and Finite Priestley Duality for Distributive $p$-Algebras

Prime filter spectra `ComplPseudocomplementedLattice.PrimeFilterSpectrum A`, Birkhoff–Stone
prime filter separation (`ComplPseudocomplementedLattice.PrimeFilterSpectrum.exists_mem_notMem`),
maximal prime filter characterizations
(`ComplPseudocomplementedLattice.PrimeFilterSpectrum.isMax_iff_mem_or_compl_mem`,
`ComplPseudocomplementedLattice.PrimeFilterSpectrum.exists_le_isMax`), contravariant functoriality
`ComplPseudocomplementedLattice.PrimeFilterSpectrum.comap`, finite Priestley representation
(`UpperSet.evalIso`, `ComplPseudocomplementedLattice.PrimeFilterSpectrum.evalEquiv`), and
Kowalski–Słomczyńska Lemma 1.7
(`ComplPseudocomplementedLattice.PPMorphism.exists_surjective_sigma_of_injective`,
`ComplPseudocomplementedLattice.PPMorphism.exists_surjective_sigma_of_embedding`).

## Main declarations

- `ComplPseudocomplementedLattice.PrimeFilterSpectrum`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.instSetLike`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.instPartialOrder`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.ext`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.le_iff_subset`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.mem_of_le`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.inf_mem_iff`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.sup_mem_iff`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.bot_notMem`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.top_mem`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.instFinite`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.exists_mem_notMem`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.isMax_iff_mem_or_compl_mem`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.exists_le_isMax`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.comap`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.mem_comap_iff`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.comap_surjective_of_injective`
- `UpperSet.evalIso`, `UpperSet.mem_evalIso_apply`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.evalEquiv`,
  `ComplPseudocomplementedLattice.PrimeFilterSpectrum.mem_evalEquiv_apply`,
  `ComplPseudocomplementedLattice.PPMorphism.exists_surjective_of_injective_dualHom`,
  `ComplPseudocomplementedLattice.PPMorphism.exists_surjective_sigma_of_injective`,
  `ComplPseudocomplementedLattice.PPMorphism.exists_surjective_sigma_of_embedding`

## References

* Zalán Gyenis, *Two questions of Kowalski-Słomczyńska*, arXiv:2607.19414 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open FirstOrder.Language PaperLib
open scoped _root_.ComplPseudocomplementedLattice

/-! ### Prime Filter Spectrum and Finite Priestley Duality -/

namespace ComplPseudocomplementedLattice

/-- The prime filter spectrum $\delta(A)$ of a lattice `A`, consisting of all prime order filters
of `A` ordered by inclusion. -/
structure PrimeFilterSpectrum (A : Type*) [Lattice A] where
  /-- The underlying order filter on `A`. -/
  toPFilter : Order.PFilter A
  /-- Primality of `toPFilter`. -/
  isPrime : toPFilter.IsPrime

namespace PrimeFilterSpectrum

section LatticeAPI

variable {A : Type*} [Lattice A]

instance instIsPrimeToPFilter (P : PrimeFilterSpectrum A) : P.toPFilter.IsPrime :=
  P.isPrime

instance instSetLike : SetLike (PrimeFilterSpectrum A) A where
  coe P := P.toPFilter
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (PrimeFilterSpectrum A) :=
  PartialOrder.ofSetLike (PrimeFilterSpectrum A)

/-- Two points of `PrimeFilterSpectrum A` coincide iff they have the same elements. -/
@[ext]
theorem ext {P Q : PrimeFilterSpectrum A} (h : ∀ a : A, a ∈ P ↔ a ∈ Q) : P = Q :=
  SetLike.ext h

/-- Order comparison on `PrimeFilterSpectrum A` coincides with subset inclusion. -/
theorem le_iff_subset {P Q : PrimeFilterSpectrum A} : P ≤ Q ↔ (P : Set A) ⊆ Q :=
  Iff.rfl

/-- Upward closure of membership in a prime filter `P : PrimeFilterSpectrum A`. -/
theorem mem_of_le {P : PrimeFilterSpectrum A} {a b : A} (hab : a ≤ b) (ha : a ∈ P) : b ∈ P :=
  P.toPFilter.mem_of_le hab ha

/-- A prime filter contains `a ⊓ b` iff it contains both `a` and `b`. -/
@[simp, grind =]
theorem inf_mem_iff {P : PrimeFilterSpectrum A} {a b : A} : a ⊓ b ∈ P ↔ a ∈ P ∧ b ∈ P :=
  P.toPFilter.inf_mem_iff

/-- Closure of `P : PrimeFilterSpectrum A` under binary meets. -/
theorem inf_mem {P : PrimeFilterSpectrum A} {a b : A} (ha : a ∈ P) (hb : b ∈ P) : a ⊓ b ∈ P :=
  P.toPFilter.inf_mem ha hb

/-- A prime filter contains `a ⊔ b` iff it contains `a` or `b`. -/
@[simp, grind =]
theorem sup_mem_iff {P : PrimeFilterSpectrum A} {a b : A} : a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P :=
  ⟨fun hab ↦ by
    by_contra h
    rw [not_or] at h
    exact (Order.IsIdeal.toIdeal P.isPrime.compl_ideal).sup_mem h.1 h.2 hab,
   fun h ↦ h.elim (P.mem_of_le le_sup_left) (P.mem_of_le le_sup_right)⟩

/-- No prime filter contains `⊥`. -/
@[simp]
theorem bot_notMem [OrderBot A] (P : PrimeFilterSpectrum A) : (⊥ : A) ∉ P := by
  obtain ⟨x, hx⟩ := P.isPrime.compl_ideal.toIdeal.nonempty
  exact fun hbot ↦ hx (P.mem_of_le bot_le hbot)

/-- Every prime filter contains `⊤`. -/
@[simp]
theorem top_mem [OrderTop A] (P : PrimeFilterSpectrum A) : (⊤ : A) ∈ P :=
  P.toPFilter.top_mem

/-- Finiteness of `PrimeFilterSpectrum A` when `A` is finite. -/
instance instFinite [Finite A] : Finite (PrimeFilterSpectrum A) :=
  Finite.of_injective ((↑) : PrimeFilterSpectrum A → Set A) SetLike.coe_injective

/-- A prime filter contains `s.inf f` iff it contains `f i` for all `i ∈ s`. -/
theorem finsetInf_mem_iff {ι : Type*} {s : Finset ι} {f : ι → A}
    {P : PrimeFilterSpectrum A} [OrderTop A] :
    s.inf f ∈ P ↔ ∀ i ∈ s, f i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih => simp [ih]

/-- A prime filter contains `s.sup f` iff it contains `f i` for some `i ∈ s`. -/
theorem finsetSup_mem_iff {ι : Type*} {s : Finset ι} {f : ι → A}
    {P : PrimeFilterSpectrum A} [OrderBot A] :
    s.sup f ∈ P ↔ ∃ i ∈ s, f i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih => simp [ih]

end LatticeAPI

section Separation

private lemma eq_bot_of_mem_principal_bot {A : Type*} [PartialOrder A] [OrderBot A]
    {x : A} (hx : x ∈ (Order.Ideal.principal (⊥ : A) : Set A)) : x = ⊥ :=
  le_bot_iff.mp (Order.Ideal.mem_principal.mp hx)

private def adjoinPFilter {A : Type*} [Lattice A] (P : Order.PFilter A) (a : A) :
    Order.PFilter A :=
  Order.IsPFilter.toPFilter
    (F := {x : A | ∃ p ∈ P, p ⊓ a ≤ x})
    (Order.IsPFilter.of_def
      ⟨P.nonempty.some ⊓ a, P.nonempty.some, P.nonempty.some_mem, le_rfl⟩
      (fun _ ⟨p₁, hp₁, hx⟩ _ ⟨p₂, hp₂, hy⟩ ↦
        ⟨_ ⊓ _, ⟨p₁ ⊓ p₂, P.inf_mem hp₁ hp₂,
          (by ac_rfl : (p₁ ⊓ p₂) ⊓ a = (p₁ ⊓ a) ⊓ (p₂ ⊓ a)).trans_le (inf_le_inf hx hy)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hxy ⟨p, hp, hpx⟩ ↦ ⟨p, hp, hpx.trans hxy⟩))

private lemma exists_primeSpectrum_of_disjoint {A : Type*} [Lattice A] [IsDistribLattice A]
    (F : Order.PFilter A) (I : Order.Ideal A) (hFI : Disjoint (F : Set A) (I : Set A)) :
    ∃ P : PrimeFilterSpectrum A, F ≤ P.toPFilter ∧ Disjoint (P : Set A) (I : Set A) := by
  let _ := IsDistribLattice.toDistribLattice (α := A)
  obtain ⟨J, hJprime, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hFI
  let pair := hJprime.toPrimePair
  refine ⟨⟨pair.F, pair.F_isPrime⟩, fun x hx ↦ ?_, ?_⟩
  · change x ∈ pair.F
    rw [← SetLike.mem_coe, ← pair.compl_I_eq_F, Set.mem_compl_iff]
    exact Set.disjoint_left.mp hFJ hx
  · rw [Set.disjoint_left]
    intro x hxP hxI
    change x ∈ pair.F at hxP
    rw [← SetLike.mem_coe, ← pair.compl_I_eq_F, Set.mem_compl_iff] at hxP
    exact hxP (hIJ hxI)

/-- **Prime Filter Separation**: if `¬ a ≤ b` in a distributive lattice `A`, there exists a prime
filter `P : PrimeFilterSpectrum A` with `a ∈ P` and `b ∉ P`. -/
theorem exists_mem_notMem {A : Type*} [Lattice A] [IsDistribLattice A]
    {a b : A} (hab : ¬ a ≤ b) :
    ∃ P : PrimeFilterSpectrum A, a ∈ P ∧ b ∉ P := by
  have hdisj : Disjoint (Order.PFilter.principal a : Set A) (Order.Ideal.principal b : Set A) :=
    Set.disjoint_left.mpr fun z hza hzb ↦
      hab ((Order.PFilter.mem_principal.mp hza).trans (Order.Ideal.mem_principal.mp hzb))
  obtain ⟨P, hFP, hPI⟩ :=
    exists_primeSpectrum_of_disjoint (Order.PFilter.principal a) (Order.Ideal.principal b) hdisj
  exact ⟨P, hFP (Order.PFilter.mem_principal.mpr le_rfl),
    Set.disjoint_right.mp hPI Order.Ideal.mem_principal_self⟩

/-- A prime filter `U` of a distributive $p$-algebra `A` is maximal iff `a ∈ U ∨ aᶜ ∈ U` for
every `a : A`. -/
theorem isMax_iff_mem_or_compl_mem {A : Type*} [PaperLib.ComplPseudocomplementedLattice A]
    [IsDistribLattice A] (U : PrimeFilterSpectrum A) :
    IsMax U ↔ ∀ a : A, a ∈ U ∨ aᶜ ∈ U := by
  refine ⟨fun hU a ↦ ?_, fun hcov Q hUQ a haQ ↦ ?_⟩
  · by_contra hnot
    rw [not_or] at hnot
    have hdisj :
        Disjoint (adjoinPFilter U.toPFilter a : Set A) (Order.Ideal.principal (⊥ : A) : Set A) := by
      rw [Set.disjoint_left]
      rintro x ⟨u, hu, hux⟩ hxbot
      exact hnot.2 (U.mem_of_le (PaperLib.ComplPseudocomplementedLattice.inf_eq_bot_iff.mp
        (le_bot_iff.mp ((inf_comm a u ▸ hux).trans (eq_bot_of_mem_principal_bot hxbot).le))) hu)
    obtain ⟨Q, hUQ, _⟩ :=
      exists_primeSpectrum_of_disjoint (adjoinPFilter U.toPFilter a) (Order.Ideal.principal ⊥) hdisj
    have hle : U ≤ Q := fun u hu ↦ hUQ ⟨u, hu, inf_le_left⟩
    have haQ : a ∈ Q := hUQ ⟨U.toPFilter.nonempty.some, U.toPFilter.nonempty.some_mem, inf_le_right⟩
    exact hnot.1 (hU hle haQ)
  · by_contra haU
    have hac : aᶜ ∈ U := (hcov a).resolve_left haU
    have hbot : a ⊓ aᶜ ∈ Q := Q.inf_mem haQ (hUQ hac)
    rw [PaperLib.ComplPseudocomplementedLattice.inf_compl_eq_bot] at hbot
    exact Q.bot_notMem hbot

/-- Every prime filter of a distributive $p$-algebra lies below a maximal prime filter. -/
theorem exists_le_isMax {A : Type*} [PaperLib.ComplPseudocomplementedLattice A]
    [IsDistribLattice A] (P : PrimeFilterSpectrum A) :
    ∃ U : PrimeFilterSpectrum A, P ≤ U ∧ IsMax U := by
  let G : Order.PFilter A := Order.IsPFilter.toPFilter
    (F := {x : A | ∃ p ∈ P, ∃ d : A, dᶜ = ⊥ ∧ p ⊓ d ≤ x})
    (Order.IsPFilter.of_def
      ⟨P.toPFilter.nonempty.some ⊓ (⊥ : A)ᶜ, P.toPFilter.nonempty.some,
        P.toPFilter.nonempty.some_mem, (⊥ : A)ᶜ,
        PaperLib.ComplPseudocomplementedLattice.compl_compl_bot, le_rfl⟩
      (fun _ ⟨p₁, hp₁, d₁, hd₁, hx⟩ _ ⟨p₂, hp₂, d₂, hd₂, hy⟩ ↦
        ⟨_ ⊓ _, ⟨p₁ ⊓ p₂, P.inf_mem hp₁ hp₂, d₁ ⊓ d₂,
          (PaperLib.ComplPseudocomplementedLattice.IsDense.inf hd₁ hd₂),
          (by ac_rfl : (p₁ ⊓ p₂) ⊓ (d₁ ⊓ d₂) = (p₁ ⊓ d₁) ⊓ (p₂ ⊓ d₂)).trans_le
            (inf_le_inf hx hy)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hxy ⟨p, hp, d, hd, hpdx⟩ ↦ ⟨p, hp, d, hd, hpdx.trans hxy⟩))
  have hdisj : Disjoint (G : Set A) (Order.Ideal.principal (⊥ : A) : Set A) := by
    rw [Set.disjoint_left]
    rintro x ⟨p, hp, d, hd, hpdx⟩ hxbot
    have hle : p ≤ dᶜ := PaperLib.ComplPseudocomplementedLattice.inf_eq_bot_iff.mp
      (le_bot_iff.mp ((inf_comm d p ▸ hpdx).trans (eq_bot_of_mem_principal_bot hxbot).le))
    rw [hd] at hle
    exact P.bot_notMem (P.mem_of_le hle hp)
  obtain ⟨U, hGU, _⟩ := exists_primeSpectrum_of_disjoint G (Order.Ideal.principal ⊥) hdisj
  refine ⟨U, fun p hp ↦
    hGU ⟨p, hp, (⊥ : A)ᶜ, PaperLib.ComplPseudocomplementedLattice.compl_compl_bot, inf_le_left⟩,
    (isMax_iff_mem_or_compl_mem U).mpr fun a ↦ ?_⟩
  have hsup : a ⊔ aᶜ ∈ U := hGU ⟨P.toPFilter.nonempty.some, P.toPFilter.nonempty.some_mem,
    a ⊔ aᶜ, PaperLib.ComplPseudocomplementedLattice.isDense_sup_compl a, inf_le_right⟩
  exact U.sup_mem_iff.mp hsup

end Separation

section Comap

variable {A B : Type*} [PaperLib.ComplPseudocomplementedLattice A] [OrderTop A]
  [IsDistribLattice A] [PaperLib.ComplPseudocomplementedLattice B] [OrderTop B]
  [IsDistribLattice B]

/-- Contravariant $\mathrm{pp}$-morphism `PrimeFilterSpectrum B →ₚₚ PrimeFilterSpectrum A`
induced by preimage
along a $p$-algebra homomorphism `f : PAlgHom A B`. -/
def comap (f : PAlgHom A B) : PrimeFilterSpectrum B →ₚₚ PrimeFilterSpectrum A where
  toFun Q :=
    { toPFilter := Order.IsPFilter.toPFilter
        (F := f ⁻¹' (Q : Set B))
        (Order.IsPFilter.of_def
          ⟨⊤, by simp⟩
          (fun a₁ ha₁ a₂ ha₂ ↦ ⟨a₁ ⊓ a₂, by
            change f (a₁ ⊓ a₂) ∈ Q
            rw [map_inf]
            exact Q.inf_mem ha₁ ha₂, inf_le_left, inf_le_right⟩)
          (fun hab ha ↦ Q.mem_of_le (OrderHomClass.mono f hab) ha))
      isPrime :=
        { compl_ideal :=
            { IsLowerSet := fun {_ _} hab hb ha ↦ hb (Q.mem_of_le (OrderHomClass.mono f hab) ha)
              Nonempty := ⟨⊥, fun hbot ↦ Q.bot_notMem (by
                change f ⊥ ∈ Q at hbot
                rwa [f.map_bot] at hbot)⟩
              Directed := fun a₁ ha₁ a₂ ha₂ ↦ ⟨a₁ ⊔ a₂, fun hsup ↦ by
                change f (a₁ ⊔ a₂) ∈ Q at hsup
                rw [map_sup, Q.sup_mem_iff] at hsup
                exact hsup.elim ha₁ ha₂, le_sup_left, le_sup_right⟩ } } }
  monotone' _ _ hQ _ ha := hQ ha
  map_maxAbove' Q := by
    ext N
    simp only [Set.mem_image, Order.mem_maxAbove_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨M, ⟨hQM, hMmax⟩, rfl⟩
      refine ⟨fun a ha ↦ hQM ha, (isMax_iff_mem_or_compl_mem _).mpr fun a ↦ ?_⟩
      change f a ∈ M ∨ f aᶜ ∈ M
      rw [f.map_compl]
      exact (isMax_iff_mem_or_compl_mem M).mp hMmax (f a)
    · rintro ⟨hQN, hNmax⟩
      let F : Order.PFilter B := Order.IsPFilter.toPFilter
        (F := {b : B | ∃ q ∈ Q, ∃ n ∈ N, q ⊓ f n ≤ b})
        (Order.IsPFilter.of_def
          ⟨⊤, ⊤, Q.top_mem, ⊤, N.top_mem, by simp⟩
          (fun _ ⟨q₁, hq₁, n₁, hn₁, hx⟩ _ ⟨q₂, hq₂, n₂, hn₂, hy⟩ ↦
            ⟨_ ⊓ _, ⟨q₁ ⊓ q₂, Q.inf_mem hq₁ hq₂, n₁ ⊓ n₂, N.inf_mem hn₁ hn₂, by
              rw [map_inf]
              exact (by ac_rfl : (q₁ ⊓ q₂) ⊓ (f n₁ ⊓ f n₂) =
                (q₁ ⊓ f n₁) ⊓ (q₂ ⊓ f n₂)).trans_le (inf_le_inf hx hy)⟩,
              inf_le_left, inf_le_right⟩)
          (fun hxy ⟨q, hq, n, hn, hqnx⟩ ↦ ⟨q, hq, n, hn, hqnx.trans hxy⟩))
      have hdisj : Disjoint (F : Set B) (Order.Ideal.principal (⊥ : B) : Set B) := by
        rw [Set.disjoint_left]
        rintro b ⟨q, hq, n, hn, hqnb⟩ hbbot
        have hle : q ≤ (f n)ᶜ := PaperLib.ComplPseudocomplementedLattice.inf_eq_bot_iff.mp
          (le_bot_iff.mp ((inf_comm (f n) q ▸ hqnb).trans (eq_bot_of_mem_principal_bot hbbot).le))
        rw [← f.map_compl] at hle
        have hnc : nᶜ ∈ N := hQN (Q.mem_of_le hle hq)
        have hbot : n ⊓ nᶜ ∈ N := N.inf_mem hn hnc
        rw [PaperLib.ComplPseudocomplementedLattice.inf_compl_eq_bot] at hbot
        exact N.bot_notMem hbot
      obtain ⟨M₀, hFM₀, _⟩ := exists_primeSpectrum_of_disjoint F (Order.Ideal.principal ⊥) hdisj
      obtain ⟨M, hM₀M, hMmax⟩ := exists_le_isMax M₀
      refine ⟨M, ⟨fun q hq ↦ hM₀M (hFM₀ ⟨q, hq, ⊤, N.top_mem, by simp⟩), hMmax⟩, ?_⟩
      exact hNmax.eq_of_ge fun n hn ↦ hM₀M (hFM₀ ⟨⊤, Q.top_mem, n, hn, by simp⟩)

/-- Membership in `PrimeFilterSpectrum.comap f Q` coincides with membership of `f a` in `Q`. -/
@[simp, grind =]
theorem mem_comap_iff (f : PAlgHom A B) (Q : PrimeFilterSpectrum B) (a : A) :
    a ∈ comap f Q ↔ f a ∈ Q :=
  Iff.rfl

/-- If `f : PAlgHom A B` is injective, then `PrimeFilterSpectrum.comap f` is surjective. -/
theorem comap_surjective_of_injective {f : PAlgHom A B} (hf : Function.Injective f) :
    Function.Surjective (comap f) := by
  intro P
  let F : Order.PFilter B := Order.IsPFilter.toPFilter
    (F := {b : B | ∃ p ∈ P, f p ≤ b})
    (Order.IsPFilter.of_def
      ⟨⊤, ⊤, P.top_mem, by simp⟩
      (fun _ ⟨p₁, hp₁, hx⟩ _ ⟨p₂, hp₂, hy⟩ ↦
        ⟨_ ⊓ _, ⟨p₁ ⊓ p₂, P.inf_mem hp₁ hp₂, by rw [map_inf]; exact inf_le_inf hx hy⟩,
          inf_le_left, inf_le_right⟩)
      (fun hxy ⟨p, hp, hpx⟩ ↦ ⟨p, hp, hpx.trans hxy⟩))
  let I : Order.Ideal B :=
    { carrier := {b : B | ∃ c : A, c ∉ P ∧ b ≤ f c}
      lower' := fun {_ _} hxy ⟨c, hc, hyc⟩ ↦ ⟨c, hc, hxy.trans hyc⟩
      nonempty' := ⟨⊥, ⊥, P.bot_notMem, bot_le⟩
      directed' := fun _ ⟨c₁, hc₁, hxc₁⟩ _ ⟨c₂, hc₂, hyc₂⟩ ↦
        ⟨_ ⊔ _, ⟨c₁ ⊔ c₂, fun hsup ↦ (P.sup_mem_iff.mp hsup).elim hc₁ hc₂,
          by rw [map_sup]; exact sup_le_sup hxc₁ hyc₂⟩, le_sup_left, le_sup_right⟩ }
  have hdisj : Disjoint (F : Set B) (I : Set B) := by
    rw [Set.disjoint_left]
    rintro b ⟨p, hp, hpb⟩ ⟨c, hc, hbc⟩
    have hle : f p ≤ f c := hpb.trans hbc
    have hpc : p ⊓ c = p := hf (by rw [map_inf, inf_eq_left.mpr hle])
    exact hc (P.mem_of_le (inf_eq_left.mp hpc) hp)
  obtain ⟨Q, hFQ, hQI⟩ := exists_primeSpectrum_of_disjoint F I hdisj
  refine ⟨Q, ext fun a ↦ ⟨fun haQ ↦ ?_, fun haP ↦ hFQ ⟨a, haP, le_rfl⟩⟩⟩
  by_contra haP
  exact Set.disjoint_left.mp hQI haQ ⟨a, haP, le_rfl⟩

end Comap

end PrimeFilterSpectrum

end ComplPseudocomplementedLattice

section

open _root_.ComplPseudocomplementedLattice (PrimeFilterSpectrum)

namespace UpperSet

/-- Principal evaluation order isomorphism `X ≃o PrimeFilterSpectrum (UpperSet X)ᵒᵈ` for any finite
partial order `X`. -/
noncomputable def evalIso (X : Type*) [PartialOrder X] [Finite X] :
    X ≃o PrimeFilterSpectrum (UpperSet X)ᵒᵈ := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let evalPrime : X → PrimeFilterSpectrum (UpperSet X)ᵒᵈ := fun x ↦
    { toPFilter := Order.IsPFilter.toPFilter
        (F := {U : (UpperSet X)ᵒᵈ | x ∈ (OrderDual.ofDual U : UpperSet X)})
        (Order.IsPFilter.of_def
          ⟨⊤, UpperSet.mem_bot (α := X) (a := x)⟩
          (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩)
          (fun {_ _} hUV hU ↦ hUV hU))
      isPrime :=
        { compl_ideal :=
            { IsLowerSet := fun {_ _} hUV hV hU ↦ hV (hUV hU)
              Nonempty := ⟨⊥, UpperSet.notMem_top (α := X) (a := x)⟩
              Directed := fun U hU V hV ↦
                ⟨U ⊔ V, fun hUV ↦ hUV.elim hU hV, le_sup_left, le_sup_right⟩ } } }
  have hsurj : Function.Surjective evalPrime := by
    intro P
    let S : Finset X := Finset.univ.filter fun x : X ↦ OrderDual.toDual (UpperSet.Ici x) ∈ P
    have hT : (Finset.univ : Finset X).sup (fun x ↦ OrderDual.toDual (UpperSet.Ici x)) = ⊤ := by
      apply OrderDual.ofDual_inj.mp
      ext y
      change y ∈ (OrderDual.ofDual ((Finset.univ : Finset X).sup
        (fun x ↦ OrderDual.toDual (UpperSet.Ici x))) : UpperSet X) ↔ True
      simp only [iff_true]
      have hle : OrderDual.toDual (UpperSet.Ici y) ≤
          (Finset.univ : Finset X).sup (fun x ↦ OrderDual.toDual (UpperSet.Ici x)) :=
        Finset.le_sup (f := fun x : X ↦ OrderDual.toDual (UpperSet.Ici x)) (Finset.mem_univ y)
      exact hle (le_rfl : y ∈ UpperSet.Ici y)
    have hTP : (Finset.univ : Finset X).sup (fun x ↦ OrderDual.toDual (UpperSet.Ici x)) ∈ P :=
      hT ▸ P.top_mem
    obtain ⟨x₁, _, hx₁⟩ := PrimeFilterSpectrum.finsetSup_mem_iff.mp hTP
    obtain ⟨x₀, hx₀S, hx₀Max⟩ := Finset.exists_max_image S
      (fun y : X ↦ (Finset.univ.filter fun z : X ↦ z ≤ y).card)
      ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, hx₁⟩⟩
    have hx₀P : OrderDual.toDual (UpperSet.Ici x₀) ∈ P := (Finset.mem_filter.mp hx₀S).2
    have hx₀_max_S : ∀ z : X, OrderDual.toDual (UpperSet.Ici z) ∈ P → x₀ ≤ z → z = x₀ := by
      intro z hzP hxz
      have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzP⟩
      have hsub : (Finset.univ.filter fun w : X ↦ w ≤ x₀) ⊆
          Finset.univ.filter fun w : X ↦ w ≤ z :=
        fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.trans hxz⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (hx₀Max z hzS)
      have hzMem : z ∈ Finset.univ.filter fun w : X ↦ w ≤ x₀ :=
        heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_rfl⟩
      exact le_antisymm (Finset.mem_filter.mp hzMem).2 hxz
    refine ⟨x₀, PrimeFilterSpectrum.ext fun U ↦ ⟨fun hx₀U ↦ ?_, fun hUP ↦ ?_⟩⟩
    · exact P.mem_of_le (UpperSet.le_Ici.mpr hx₀U) hx₀P
    · let TU : Finset X := Finset.univ.filter fun y : X ↦ y ∈ (OrderDual.ofDual U : UpperSet X)
      have hTU : TU.sup (fun y ↦ OrderDual.toDual (UpperSet.Ici y)) = U := by
        refine le_antisymm (Finset.sup_le fun y hy ↦ UpperSet.le_Ici.mpr
          (Finset.mem_filter.mp hy).2) fun y hy ↦ ?_
        have hle : OrderDual.toDual (UpperSet.Ici y) ≤
            TU.sup (fun y ↦ OrderDual.toDual (UpperSet.Ici y)) :=
          Finset.le_sup (f := fun y : X ↦ OrderDual.toDual (UpperSet.Ici y))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
        exact hle (le_rfl : y ∈ UpperSet.Ici y)
      obtain ⟨y, hyTU, hyP⟩ := PrimeFilterSpectrum.finsetSup_mem_iff.mp (hTU ▸ hUP)
      have hyU : y ∈ (OrderDual.ofDual U : UpperSet X) := (Finset.mem_filter.mp hyTU).2
      let M : (UpperSet X)ᵒᵈ :=
        OrderDual.toDual (UpperSet.Ici x₀) ⊓ OrderDual.toDual (UpperSet.Ici y)
      have hMP : M ∈ P := P.inf_mem_iff.mpr ⟨hx₀P, hyP⟩
      let TZ : Finset X := Finset.univ.filter fun z : X ↦ x₀ ≤ z ∧ y ≤ z
      have hTZ : TZ.sup (fun z ↦ OrderDual.toDual (UpperSet.Ici z)) = M := by
        refine le_antisymm (Finset.sup_le fun z hz ↦ le_inf
          (UpperSet.le_Ici.mpr (Finset.mem_filter.mp hz).2.1)
          (UpperSet.le_Ici.mpr (Finset.mem_filter.mp hz).2.2)) fun z hz ↦ ?_
        have hle : OrderDual.toDual (UpperSet.Ici z) ≤
            TZ.sup (fun z ↦ OrderDual.toDual (UpperSet.Ici z)) :=
          Finset.le_sup (f := fun z : X ↦ OrderDual.toDual (UpperSet.Ici z))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
        exact hle (le_rfl : z ∈ UpperSet.Ici z)
      obtain ⟨z, hzTZ, hzP⟩ := PrimeFilterSpectrum.finsetSup_mem_iff.mp (hTZ ▸ hMP)
      have hz_le : x₀ ≤ z ∧ y ≤ z := (Finset.mem_filter.mp hzTZ).2
      obtain rfl : z = x₀ := hx₀_max_S z hzP hz_le.1
      exact (OrderDual.ofDual U : UpperSet X).upper hz_le.2 hyU
  have hinj : Function.Injective evalPrime := by
    intro x₁ x₂ hEq
    have h12 : OrderDual.toDual (UpperSet.Ici x₁) ∈ evalPrime x₂ :=
      hEq ▸ (le_rfl : x₁ ≤ x₁)
    have h21 : OrderDual.toDual (UpperSet.Ici x₂) ∈ evalPrime x₁ :=
      hEq.symm ▸ (le_rfl : x₂ ≤ x₂)
    exact le_antisymm h12 h21
  exact
    { toEquiv := Equiv.ofBijective evalPrime ⟨hinj, hsurj⟩
      map_rel_iff' := fun {x₁ x₂} ↦ by
        change evalPrime x₁ ≤ evalPrime x₂ ↔ x₁ ≤ x₂
        exact ⟨fun h ↦ h (x := OrderDual.toDual (UpperSet.Ici x₁)) (le_rfl : x₁ ≤ x₁),
          fun h U hxU ↦ (OrderDual.ofDual U : UpperSet X).upper h hxU⟩ }

/-- Membership in `UpperSet.evalIso X x` characterizes `x ∈ OrderDual.ofDual U`. -/
@[simp]
theorem mem_evalIso_apply {X : Type*} [PartialOrder X] [Finite X]
    (x : X) (U : (UpperSet X)ᵒᵈ) :
    U ∈ evalIso X x ↔ x ∈ OrderDual.ofDual U := by
  dsimp only [evalIso]
  rfl

end UpperSet

end

namespace ComplPseudocomplementedLattice

namespace PrimeFilterSpectrum

/-- Evaluation homomorphism `A →ₚ (UpperSet (PrimeFilterSpectrum A))ᵒᵈ` mapping
`a ↦ {P | a ∈ P}`. -/
def evalHom (A : Type*) [PaperLib.ComplPseudocomplementedLattice A] [IsDistribLattice A] :
    PAlgHom A (UpperSet (PrimeFilterSpectrum A))ᵒᵈ where
  toFun a := OrderDual.toDual ⟨{P : PrimeFilterSpectrum A | a ∈ P}, fun _ _ hPQ haP ↦ hPQ haP⟩
  map_sup' a b := by
    apply OrderDual.ofDual_inj.mp
    ext P
    exact PrimeFilterSpectrum.sup_mem_iff
  map_inf' a b := by
    apply OrderDual.ofDual_inj.mp
    ext P
    exact PrimeFilterSpectrum.inf_mem_iff
  map_bot' := by
    apply OrderDual.ofDual_inj.mp
    ext P
    exact ⟨fun h ↦ False.elim (P.bot_notMem h), False.elim⟩
  map_compl' a := by
    apply OrderDual.ofDual_inj.mp
    ext P
    change aᶜ ∈ P ↔ ∀ Q : PrimeFilterSpectrum A, P ≤ Q → a ∉ Q
    refine ⟨fun hac Q hPQ haQ ↦ Q.bot_notMem ?_, fun hnot ↦ ?_⟩
    · have hbot : a ⊓ aᶜ ∈ Q := Q.inf_mem haQ (hPQ hac)
      rwa [PaperLib.ComplPseudocomplementedLattice.inf_compl_eq_bot] at hbot
    · by_contra hac
      have hdisj :
          Disjoint (adjoinPFilter P.toPFilter a : Set A)
            (Order.Ideal.principal (⊥ : A) : Set A) := by
        rw [Set.disjoint_left]
        rintro x ⟨p, hp, hpx⟩ hxbot
        exact hac (P.mem_of_le (PaperLib.ComplPseudocomplementedLattice.inf_eq_bot_iff.mp
          (le_bot_iff.mp ((inf_comm a p ▸ hpx).trans (eq_bot_of_mem_principal_bot hxbot).le))) hp)
      obtain ⟨Q, hPQ, _⟩ :=
        exists_primeSpectrum_of_disjoint (adjoinPFilter P.toPFilter a)
          (Order.Ideal.principal ⊥) hdisj
      exact hnot Q (fun p hp ↦ hPQ ⟨p, hp, inf_le_left⟩)
        (hPQ ⟨P.toPFilter.nonempty.some, P.toPFilter.nonempty.some_mem, inf_le_right⟩)

/-- Finite Priestley representation isomorphism `A ≃ₚ (UpperSet (PrimeFilterSpectrum A))ᵒᵈ`. -/
noncomputable def evalEquiv (A : Type*)
    [PaperLib.ComplPseudocomplementedLattice A] [OrderTop A] [IsDistribLattice A] [Finite A] :
    A ≃ₚ (UpperSet (PrimeFilterSpectrum A))ᵒᵈ := by
  have hinj : Function.Injective (evalHom A) := by
    intro a b hEq
    have hab : a ≤ b := by
      by_contra hnot
      obtain ⟨P, haP, hbP⟩ := exists_mem_notMem hnot
      have hP := congrArg
        (fun U : (UpperSet (PrimeFilterSpectrum A))ᵒᵈ ↦ P ∈ OrderDual.ofDual U) hEq
      exact hbP (hP.mp haP)
    have hba : b ≤ a := by
      by_contra hnot
      obtain ⟨P, hbP, haP⟩ := exists_mem_notMem hnot
      have hP := congrArg
        (fun U : (UpperSet (PrimeFilterSpectrum A))ᵒᵈ ↦ P ∈ OrderDual.ofDual U) hEq
      exact haP (hP.mpr hbP)
    exact le_antisymm hab hba
  have hsurj : Function.Surjective (evalHom A) := by
    classical
    let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype (PrimeFilterSpectrum A) := Fintype.ofFinite (PrimeFilterSpectrum A)
    intro U
    let aP : PrimeFilterSpectrum A → A := fun P ↦ (Finset.univ.filter fun x : A ↦ x ∈ P).inf id
    have haP_mem : ∀ P : PrimeFilterSpectrum A, aP P ∈ P := fun P ↦
      finsetInf_mem_iff.mpr fun x hx ↦ (Finset.mem_filter.mp hx).2
    have haP_iff : ∀ P Q : PrimeFilterSpectrum A, aP P ∈ Q ↔ P ≤ Q := fun P Q ↦
      ⟨fun haQ x hxP ↦ Q.mem_of_le (Finset.inf_le (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxP⟩)) haQ, fun hPQ ↦ hPQ (haP_mem P)⟩
    let a : A := (Finset.univ.filter fun P : PrimeFilterSpectrum A ↦ P ∈ OrderDual.ofDual U).sup aP
    refine ⟨a, OrderDual.ofDual_inj.mp (UpperSet.ext (Set.ext fun Q ↦ ?_))⟩
    change a ∈ Q ↔ Q ∈ OrderDual.ofDual U
    rw [finsetSup_mem_iff]
    refine ⟨?_, fun hQU ↦ ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQU⟩, haP_mem Q⟩⟩
    rintro ⟨P, hPU, haPQ⟩
    exact (OrderDual.ofDual U).upper ((haP_iff P Q).mp haPQ) (Finset.mem_filter.mp hPU).2
  exact PAlgEquiv.ofBijective (evalHom A) ⟨hinj, hsurj⟩

/-- Membership in `PrimeFilterSpectrum.evalEquiv A a` characterizes `a ∈ P`. -/
@[simp]
theorem mem_evalEquiv_apply (A : Type*)
    [PaperLib.ComplPseudocomplementedLattice A] [OrderTop A] [IsDistribLattice A] [Finite A]
    (a : A) (P : PrimeFilterSpectrum A) :
    P ∈ OrderDual.ofDual (evalEquiv A a) ↔ a ∈ P :=
  Iff.rfl

end PrimeFilterSpectrum

namespace PPMorphism

/-- Every injective `PAlgHom (UpperSet Y)ᵒᵈ (UpperSet Z)ᵒᵈ` between dual algebras of finite
partial orders is induced by a surjective `PPMorphism Z →ₚₚ Y`. -/
theorem exists_surjective_of_injective_dualHom {Z Y : Type*}
    [PartialOrder Z] [Finite Z] [PartialOrder Y] [Finite Y]
    (φ : PAlgHom (UpperSet Y)ᵒᵈ (UpperSet Z)ᵒᵈ) (hφ : Function.Injective φ) :
    ∃ f : Z →ₚₚ Y, Function.Surjective f := by
  let f : Z →ₚₚ Y :=
    (ofOrderIso (UpperSet.evalIso Y).symm).comp
      ((PrimeFilterSpectrum.comap φ).comp (ofOrderIso (UpperSet.evalIso Z)))
  refine ⟨f, ?_⟩
  dsimp only [f, comp_apply, ofOrderIso_apply]
  exact (UpperSet.evalIso Y).symm.surjective.comp
    ((PrimeFilterSpectrum.comap_surjective_of_injective hφ).comp (UpperSet.evalIso Z).surjective)

/-- **Kowalski–Słomczyńska Lemma 1.7**: for any finite index type `I`, finite partial orders
`X : I → Type*`, finite partial order `Y`, and injective homomorphism
`φ : PAlgHom (UpperSet Y)ᵒᵈ (∀ i, (UpperSet (X i))ᵒᵈ)`, there exists a surjective
`PPMorphism` `(Σ i, X i) →ₚₚ Y`. -/
theorem exists_surjective_sigma_of_injective {I : Type*} [Finite I]
    (X : I → Type*) [∀ i, PartialOrder (X i)] [∀ i, Finite (X i)]
    (Y : Type*) [PartialOrder Y] [Finite Y]
    (φ : PAlgHom (UpperSet Y)ᵒᵈ (∀ i, (UpperSet (X i))ᵒᵈ)) (hφ : Function.Injective φ) :
    ∃ f : (Σ i, X i) →ₚₚ Y, Function.Surjective f := by
  let ψ : PAlgHom (UpperSet Y)ᵒᵈ (UpperSet (Σ i, X i))ᵒᵈ :=
    (UpperSet.sigmaEquiv X).symm.toPAlgHom.comp φ
  have hψ : Function.Injective ψ := (UpperSet.sigmaEquiv X).symm.injective.comp hφ
  exact exists_surjective_of_injective_dualHom ψ hψ

/-- First-order embedding variant of **Kowalski–Słomczyńska Lemma 1.7** under `piStructure`. -/
theorem exists_surjective_sigma_of_embedding {I : Type*} [Finite I]
    (X : I → Type*) [∀ i, PartialOrder (X i)] [∀ i, Finite (X i)]
    (Y : Type*) [PartialOrder Y] [Finite Y]
    (emb : @FirstOrder.Language.Embedding pAlgLanguage (UpperSet Y)ᵒᵈ
      (∀ i, (UpperSet (X i))ᵒᵈ) (UpperSet.instPAlgStructure Y)
      (@FirstOrder.Language.piStructure pAlgLanguage I (fun i ↦ (UpperSet (X i))ᵒᵈ)
        (fun i ↦ UpperSet.instPAlgStructure (X i)))) :
    ∃ f : (Σ i, X i) →ₚₚ Y, Function.Surjective f := by
  let φ : PAlgHom (UpperSet Y)ᵒᵈ (∀ i, (UpperSet (X i))ᵒᵈ) :=
    { toFun := emb
      map_sup' := fun a b ↦ emb.map_fun PAlgFunc.sup ![a, b]
      map_inf' := fun a b ↦ emb.map_fun PAlgFunc.inf ![a, b]
      map_bot' := emb.map_fun PAlgFunc.bot Fin.elim0
      map_compl' := fun a ↦ emb.map_fun PAlgFunc.compl ![a] }
  exact exists_surjective_sigma_of_injective X Y φ emb.injective

end PPMorphism

end ComplPseudocomplementedLattice

