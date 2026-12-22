module

public import PaperLib.Algebra.Tropical.Prevaluation.WeightValuation
public import Mathlib.Algebra.MvPolynomial.Variables

import Mathlib.LinearAlgebra.StdBasis

/-!
# Tropical Bending Loci, Tropical Varieties, Tropical Bases, and Non-Vacuity Witnesses

This module defines tropical bending loci, tropical varieties, and tropical bases over absorptive
idempotent commutative semirings, proves the presentation-kernel tropical variety inclusion and
pointwise persistence of tropical bases, and establishes non-vacuity and non-tautology witnesses
over `ℚ`:

1. **Tropical Bending Loci, Tropical Varieties, and Tropical Bases**:
   `MvPolynomial.tropBendingLocus`, `MvPolynomial.tropVariety`, and `MvPolynomial.IsTropicalBasis`
   formalize tropical hypersurfaces, varieties, and bases over any `IdempotentSemiring O`,
   together with order-theoretic characterizations, pointwise decomposition over `α → O`, and
   function-space persistence `MvPolynomial.IsTropicalBasis.pi`.
2. **Presentation-Kernel Tropical Variety Inclusion**:
   `TropicalValuation.mem_tropVariety_ker_aeval` establishes the generalized Kapranov inclusion
   `(fun s ↦ v (b s)) ∈ MvPolynomial.tropVariety O (ker (aeval b))` for any tropical valuation `v`
   on a commutative `k`-algebra.
3. **Basis-Induced Prevaluations and Non-Vacuity Witnesses**:
   `TropicalPrevaluation.ofBasis` constructs coordinate-support prevaluations from a basis, and
   `TropicalPrevaluation.exists_isAdaptedBasis_and_not_rat`,
   `TropicalQuasivaluation.exists_quasivaluation_not_mul_and_valuation_rat`, and
   `MvPolynomial.exists_isTropicalBasis_and_not_rat` witness non-vacuity and non-tautology over `ℚ`.

## Main declarations

* `MvPolynomial.tropBendingLocus`, `MvPolynomial.mem_tropBendingLocus_iff`,
  `MvPolynomial.mem_tropBendingLocus_iff_forall_ne_le`,
  `MvPolynomial.mem_tropBendingLocus_iff_zero_or_exists_ne_le`
* `MvPolynomial.tropVariety`, `MvPolynomial.tropVariety_antitone`,
  `MvPolynomial.IsTropicalBasis`, `MvPolynomial.IsTropicalBasis.pi`
* `TropicalValuation.mem_tropVariety_ker_aeval`
* `TropicalPrevaluation.ofBasis`, `TropicalPrevaluation.exists_isAdaptedBasis_and_not_rat`,
  `TropicalPrevaluation.exists_isPushforward_and_not_rat`
* `TropicalQuasivaluation.exists_quasivaluation_not_mul_and_valuation_rat`
* `MvPolynomial.exists_isTropicalBasis_and_not_rat`
-/

@[expose] public section

/-! ### Tropical Bending Loci, Tropical Varieties, and Tropical Bases -/

namespace MvPolynomial

section BendingLocus

variable {R σ : Type*} [CommRing R]

private theorem exists_mem_eq_tsum {α P : Type*} [IdempotentSemiring P] [Std.IsLinearOrder P]
    {s : Finset α} (hs : s.Nonempty) (f : α → P) :
    ∃ a ∈ s, IdempotentSemiring.tsum s f = f a := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, IdempotentSemiring.tsum_singleton a f⟩
  | cons a t hat ht ih =>
    obtain ⟨b, hbt, hb⟩ := ih
    rw [Finset.cons_eq_insert, IdempotentSemiring.tsum_insert, hb]
    rcases Std.IsLinearOrder.le_total (f a) (f b) with hab | hba
    · exact ⟨a, Finset.mem_insert_self a t, IdempotentSemiring.add_eq_left hab⟩
    · exact ⟨b, Finset.mem_insert_of_mem hbt, IdempotentSemiring.add_eq_right hba⟩

/-- The *tropical bending locus* `Trop_O(p) ⊆ (σ → O)` of `p : MvPolynomial σ R`. -/
def tropBendingLocus (O : Type*) [IdempotentSemiring O] (p : MvPolynomial σ R) :
    Set (σ → O) :=
  {ψ : σ → O | ∀ m ∈ p.support,
    IdempotentSemiring.tsum p.support (tropMonomialEval ψ) =
      IdempotentSemiring.tsum (@Finset.erase _ (Classical.decEq _) p.support m)
        (tropMonomialEval ψ)}

/-- Explicit set-builder formula for `MvPolynomial.tropBendingLocus`. -/
theorem tropBendingLocus_def (O : Type*) [IdempotentSemiring O] (p : MvPolynomial σ R) :
    tropBendingLocus O p =
      {ψ : σ → O | ∀ m ∈ p.support,
        IdempotentSemiring.tsum p.support (tropMonomialEval ψ) =
          IdempotentSemiring.tsum (@Finset.erase _ (Classical.decEq _) p.support m)
            (tropMonomialEval ψ)} := rfl

/-- Membership in `tropBendingLocus O p` under any `DecidableEq (σ →₀ ℕ)` instance. -/
@[simp, grind =]
theorem mem_tropBendingLocus_iff [DecidableEq (σ →₀ ℕ)] {O : Type*} [IdempotentSemiring O]
    {p : MvPolynomial σ R} {ψ : σ → O} :
    ψ ∈ tropBendingLocus O p ↔
      ∀ m ∈ p.support,
        IdempotentSemiring.tsum p.support (tropMonomialEval ψ) =
          IdempotentSemiring.tsum (p.support.erase m) (tropMonomialEval ψ) := by
  have heq : ∀ m : σ →₀ ℕ,
      @Finset.erase _ (Classical.decEq _) p.support m = p.support.erase m := by
    intro m; ext n; simp only [Finset.mem_erase]
  change (∀ m ∈ p.support, _) ↔ _
  simp only [heq]

/-- `DecidableEq`-free universal lower-bound characterization of `tropBendingLocus O p`. -/
theorem mem_tropBendingLocus_iff_forall_ne_le {O : Type*} [IdempotentSemiring O]
    {p : MvPolynomial σ R} {ψ : σ → O} :
    ψ ∈ tropBendingLocus O p ↔
      ∀ m ∈ p.support, ∀ r : O,
        (∀ n ∈ p.support, n ≠ m → r ≤ tropMonomialEval ψ n) → r ≤ tropMonomialEval ψ m := by
  classical
  rw [mem_tropBendingLocus_iff]
  refine forall₂_congr fun m hm ↦ ?_
  nth_rw 1 [← Finset.insert_erase hm]
  rw [IdempotentSemiring.tsum_insert]
  rw [IdempotentSemiring.add_eq_right_iff]
  exact ⟨fun hle r hr ↦ (IdempotentSemiring.le_tsum_iff.mpr fun n hn ↦
      hr n (Finset.mem_of_mem_erase hn) (Finset.ne_of_mem_erase hn)).trans hle,
    fun hall ↦ hall _ fun n hn hne ↦
      IdempotentSemiring.tsum_le_of_mem (Finset.mem_erase.mpr ⟨hne, hn⟩)⟩

/-- Over a linearly ordered `O`, `ψ ∈ tropBendingLocus O p` iff every `m ∈ p.support` either
evaluates to `0` or is dominated by another `n ∈ p.support` (`n ≠ m`). -/
theorem mem_tropBendingLocus_iff_zero_or_exists_ne_le {O : Type*} [IdempotentSemiring O]
    [Std.IsLinearOrder O] {p : MvPolynomial σ R} {ψ : σ → O} :
    ψ ∈ tropBendingLocus O p ↔
      ∀ m ∈ p.support,
        tropMonomialEval ψ m = 0 ∨
          ∃ n ∈ p.support, n ≠ m ∧ tropMonomialEval ψ n ≤ tropMonomialEval ψ m := by
  classical
  rw [mem_tropBendingLocus_iff]
  refine forall₂_congr fun m hm ↦ ?_
  nth_rw 1 [← Finset.insert_erase hm]
  rw [IdempotentSemiring.tsum_insert]
  rw [IdempotentSemiring.add_eq_right_iff]
  rcases (p.support.erase m).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, IdempotentSemiring.tsum_empty, IdempotentSemiring.zero_le_iff]
    exact ⟨fun h0 ↦ Or.inl h0, fun h ↦ h.elim id fun ⟨n, hn, hnm, _⟩ ↦
      absurd (Finset.mem_erase.mpr ⟨hnm, hn⟩) (hemp ▸ Finset.notMem_empty n)⟩
  · obtain ⟨n₀, hn₀_mem, hn₀_eq⟩ := exists_mem_eq_tsum hne (tropMonomialEval ψ)
    rw [hn₀_eq]
    refine ⟨fun hle ↦ Or.inr ⟨n₀, Finset.mem_of_mem_erase hn₀_mem,
      Finset.ne_of_mem_erase hn₀_mem, hle⟩, ?_⟩
    rintro (h0 | ⟨n, hn, hnm, hle⟩)
    · rw [h0]; exact IdempotentSemiring.le_zero _
    · rw [← hn₀_eq]
      exact (IdempotentSemiring.tsum_le_of_mem (Finset.mem_erase.mpr ⟨hnm, hn⟩)).trans hle

/-- The tropical bending locus of the zero polynomial is all of `σ → O`. -/
@[simp]
theorem tropBendingLocus_zero (O : Type*) [IdempotentSemiring O] :
    tropBendingLocus O (0 : MvPolynomial σ R) = Set.univ := by
  classical
  ext ψ
  simp [mem_tropBendingLocus_iff]

/-- Pointwise decomposition of `tropBendingLocus` over `α → O`. -/
theorem mem_tropBendingLocus_pi_iff {α O : Type*} [IdempotentSemiring O]
    {p : MvPolynomial σ R} {Ψ : σ → α → O} :
    Ψ ∈ tropBendingLocus (α → O) p ↔
      ∀ a : α, (fun s ↦ Ψ s a) ∈ tropBendingLocus O p := by
  classical
  simp only [mem_tropBendingLocus_iff, funext_iff, IdempotentSemiring.tsum_apply,
    tropMonomialEval_pi_apply]
  exact ⟨fun h a m hm ↦ h m hm a, fun h m hm a ↦ h a m hm⟩

/-- The *tropical variety* `Trop_O(I) = ⋂_{p ∈ I} Trop_O(p)` of `I : Ideal (MvPolynomial σ R)`. -/
def tropVariety (O : Type*) [IdempotentSemiring O] (I : Ideal (MvPolynomial σ R)) :
    Set (σ → O) := ⋂ p ∈ I, tropBendingLocus O p

/-- Explicit intersection formula for `MvPolynomial.tropVariety`. -/
theorem tropVariety_def (O : Type*) [IdempotentSemiring O] (I : Ideal (MvPolynomial σ R)) :
    tropVariety O I = ⋂ p ∈ I, tropBendingLocus O p := rfl

/-- Membership characterization for `MvPolynomial.tropVariety`. -/
@[simp, grind =]
theorem mem_tropVariety_iff {O : Type*} [IdempotentSemiring O] {I : Ideal (MvPolynomial σ R)}
    {ψ : σ → O} : ψ ∈ tropVariety O I ↔ ∀ p ∈ I, ψ ∈ tropBendingLocus O p := Set.mem_iInter₂

/-- `tropVariety O` reverses inclusions of ideals. -/
theorem tropVariety_antitone (O : Type*) [IdempotentSemiring O] :
    Antitone (tropVariety (R := R) (σ := σ) O) :=
  fun _ _ hIJ _ hψ ↦ mem_tropVariety_iff.mpr fun p hp ↦ mem_tropVariety_iff.mp hψ p (hIJ hp)

/-- The tropical variety of the zero ideal `⊥` is all of `σ → O`. -/
@[simp]
theorem tropVariety_bot (O : Type*) [IdempotentSemiring O] :
    tropVariety O (⊥ : Ideal (MvPolynomial σ R)) = Set.univ := by
  ext ψ; simp only [mem_tropVariety_iff, Ideal.mem_bot, forall_eq, tropBendingLocus_zero,
    Set.mem_univ]

/-- Pointwise decomposition of `tropVariety` over `α → O`. -/
theorem mem_tropVariety_pi_iff {α O : Type*} [IdempotentSemiring O]
    {I : Ideal (MvPolynomial σ R)} {Ψ : σ → α → O} :
    Ψ ∈ tropVariety (α → O) I ↔ ∀ a : α, (fun s ↦ Ψ s a) ∈ tropVariety O I := by
  simp only [mem_tropVariety_iff, mem_tropBendingLocus_pi_iff]
  exact ⟨fun h a p hp ↦ h p hp a, fun h p hp a ↦ h a p hp⟩

/-- A subset `G ⊆ I` is a *tropical basis* of `I : Ideal (MvPolynomial σ R)` over `O` if
`tropVariety O I = ⋂ g ∈ G, tropBendingLocus O g`. -/
def IsTropicalBasis (O : Type*) [IdempotentSemiring O] (I : Ideal (MvPolynomial σ R))
    (G : Set (MvPolynomial σ R)) : Prop :=
  G ⊆ I ∧ tropVariety O I = ⋂ g ∈ G, tropBendingLocus O g

/-- Explicit defining formula for `MvPolynomial.IsTropicalBasis`. -/
theorem isTropicalBasis_def (O : Type*) [IdempotentSemiring O] (I : Ideal (MvPolynomial σ R))
    (G : Set (MvPolynomial σ R)) :
    IsTropicalBasis O I G = (G ⊆ I ∧ tropVariety O I = ⋂ g ∈ G, tropBendingLocus O g) := rfl

/-- Explicit characterization of `MvPolynomial.IsTropicalBasis`. -/
@[grind =]
theorem isTropicalBasis_iff {O : Type*} [IdempotentSemiring O] {I : Ideal (MvPolynomial σ R)}
    {G : Set (MvPolynomial σ R)} :
    IsTropicalBasis O I G ↔ G ⊆ I ∧ tropVariety O I = ⋂ g ∈ G, tropBendingLocus O g := Iff.rfl

namespace IsTropicalBasis

/-- Every tropical basis `G` of `I` is contained in `I`. -/
theorem subset {O : Type*} [IdempotentSemiring O] {I : Ideal (MvPolynomial σ R)}
    {G : Set (MvPolynomial σ R)} (hG : IsTropicalBasis O I G) : G ⊆ I := hG.1

/-- Equality `tropVariety O I = ⋂ g ∈ G, tropBendingLocus O g` for a tropical basis `G`. -/
theorem tropVariety_eq {O : Type*} [IdempotentSemiring O] {I : Ideal (MvPolynomial σ R)}
    {G : Set (MvPolynomial σ R)} (hG : IsTropicalBasis O I G) :
    tropVariety O I = ⋂ g ∈ G, tropBendingLocus O g := hG.2

/-- Membership in `tropVariety O I` via a tropical basis `G`. -/
theorem mem_tropVariety_iff {O : Type*} [IdempotentSemiring O] {I : Ideal (MvPolynomial σ R)}
    {G : Set (MvPolynomial σ R)} (hG : IsTropicalBasis O I G) {ψ : σ → O} :
    ψ ∈ tropVariety O I ↔ ∀ g ∈ G, ψ ∈ tropBendingLocus O g := by rw [hG.2, Set.mem_iInter₂]

/-- Reverse-inclusion constructor for `IsTropicalBasis`. -/
theorem of_subset {O : Type*} [IdempotentSemiring O] {I : Ideal (MvPolynomial σ R)}
    {G : Set (MvPolynomial σ R)} (hGI : G ⊆ I)
    (hsub : (⋂ g ∈ G, tropBendingLocus O g) ⊆ tropVariety O I) :
    IsTropicalBasis O I G :=
  ⟨hGI, Set.Subset.antisymm (fun _ hψ ↦ Set.mem_iInter₂.mpr fun g hg ↦
    MvPolynomial.mem_tropVariety_iff.mp hψ g (hGI hg)) hsub⟩

/-- **Pointwise function-semiring persistence of tropical bases**: `IsTropicalBasis O I G` implies
`IsTropicalBasis (α → O) I G` for every type `α`. -/
theorem pi {O : Type*} [IdempotentSemiring O] {I : Ideal (MvPolynomial σ R)}
    {G : Set (MvPolynomial σ R)} (hG : IsTropicalBasis O I G) (α : Type*) :
    IsTropicalBasis (α → O) I G := by
  refine of_subset hG.1 fun Ψ hΨ ↦ ?_
  rw [mem_tropVariety_pi_iff]
  exact fun a ↦ hG.mem_tropVariety_iff.mpr fun g hg ↦
    (mem_tropBendingLocus_pi_iff.mp (Set.mem_iInter₂.mp hΨ g hg)) a

end IsTropicalBasis

end BendingLocus

end MvPolynomial

namespace TropicalValuation

/-- **Presentation-kernel tropical variety theorem (generalized Kapranov inclusion)**: for any
commutative `k`-algebra `A`, tropical valuation `v : TropicalValuation k A O`, and family
`b : σ → A`, `(fun s ↦ v (b s)) ∈ MvPolynomial.tropVariety O (ker (aeval b))`. -/
theorem mem_tropVariety_ker_aeval {k A O σ : Type*} [Field k] [CommRing A] [Algebra k A]
    [IdempotentSemiring O] (v : TropicalValuation k A O) (b : σ → A) :
    (fun s ↦ v (b s)) ∈
      MvPolynomial.tropVariety O (RingHom.ker (MvPolynomial.aeval (R := k) b).toRingHom) := by
  classical
  rw [MvPolynomial.mem_tropVariety_iff]
  intro p hp
  rw [MvPolynomial.mem_tropBendingLocus_iff]
  intro m hm
  have heval : MvPolynomial.aeval b p = 0 := hp
  rw [MvPolynomial.as_sum p, map_sum] at heval
  have hterm : ∀ n ∈ p.support,
      v (MvPolynomial.aeval b (MvPolynomial.monomial n (p.coeff n))) =
        MvPolynomial.tropMonomialEval (fun s ↦ v (b s)) n := by
    intro n hn
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def,
      v.map_smul_of_ne_zero (MvPolynomial.mem_support_iff.mp hn),
      Finsupp.prod, MvPolynomial.tropMonomialEval_def, Finsupp.prod, v.map_prod]
    exact Finset.prod_congr rfl fun s _ ↦ v.map_pow (b s) (n s)
  rw [IdempotentSemiring.tsum_congr fun n hn ↦ (hterm n hn).symm,
    IdempotentSemiring.tsum_congr fun n hn ↦ (hterm n (Finset.mem_of_mem_erase hn)).symm]
  exact v.toTropicalPrevaluation.tsum_eq_tsum_erase_of_sum_eq_zero heval hm

end TropicalValuation

/-! ### Non-Vacuity and Non-Tautology Witnesses on `[Nontrivial]` `ℚ`-Modules and Algebras -/

namespace TropicalPrevaluation

/-- Coordinate-support prevaluation induced by any `k`-basis `b` and weights `w : ι → O`. -/
def ofBasis {k E O ι : Type*} [DivisionRing k] [AddCommGroup E] [Module k E]
    [IdempotentSemiring O] (b : Module.Basis ι k E) (w : ι → O) :
    TropicalPrevaluation k E O where
  toFun f := IdempotentSemiring.tsum (b.repr f).support w
  map_zero' := by rw [b.repr.map_zero, Finsupp.support_zero, IdempotentSemiring.tsum_empty]
  add_le_map_add' f g := by
    classical
    rw [b.repr.map_add]
    exact (IdempotentSemiring.tsum_union _ _ w).symm.trans_le
      (IdempotentSemiring.tsum_anti_subset Finsupp.support_add w)
  map_smul_ne_zero' {c} hc f := by
    rw [b.repr.map_smul, Finsupp.support_smul_eq hc]

/-- Evaluation formula for `TropicalPrevaluation.ofBasis`. -/
@[simp, grind =]
theorem ofBasis_apply {k E O ι : Type*} [DivisionRing k] [AddCommGroup E] [Module k E]
    [IdempotentSemiring O] (b : Module.Basis ι k E) (w : ι → O) (f : E) :
    ofBasis b w f = IdempotentSemiring.tsum (b.repr f).support w := rfl

/-- Non-vacuity and non-tautology witness for `IsAdaptedBasis` on `Fin 2 → ℚ`: the standard basis
`Pi.basisFun ℚ (Fin 2)` is adapted to `ofBasis (Pi.basisFun ℚ (Fin 2)) ![trop 1, trop 2]`, whereas
the sheared basis `(![1, 0], ![1, 1])` is not adapted. -/
theorem exists_isAdaptedBasis_and_not_rat :
    ∃ (v : TropicalPrevaluation ℚ (Fin 2 → ℚ) (MinTropical (WithTop ℤ)))
      (b₁ b₂ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)),
      v.IsAdaptedBasis b₁ ∧ ¬ v.IsAdaptedBasis b₂ := by
  let b₁ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  let w : Fin 2 → MinTropical (WithTop ℤ) :=
    ![MinTropical.trop ((1 : ℤ) : WithTop ℤ), MinTropical.trop ((2 : ℤ) : WithTop ℤ)]
  let v := ofBasis b₁ w
  let e : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x ↦ ![x 0 + x 1, x 1]
      invFun := fun y ↦ ![y 0 - y 1, y 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_add_add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_add]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp }
  let b₂ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := b₁.map e
  refine ⟨v, b₁, b₂, (v.isAdaptedBasis_iff_eq_tsum b₁).mpr fun f ↦ ?_, ?_⟩
  · rw [ofBasis_apply]; refine IdempotentSemiring.tsum_congr fun i _ ↦ ?_
    rw [ofBasis_apply, Module.Basis.repr_self, Finsupp.support_single i one_ne_zero,
      IdempotentSemiring.tsum_singleton]
  · rw [isAdaptedBasis_iff_eq_tsum]
    intro hadapt
    have hval := hadapt ![(0 : ℚ), 1]
    have hsupp_f : (b₁.repr ![(0 : ℚ), 1]).support = {1} := by
      ext i; fin_cases i <;> simp [b₁]
    have hsupp_b20 : (b₁.repr (b₂ 0)).support = {0} := by
      ext i; fin_cases i <;> simp [b₂, b₁, e]
    have hsupp_b21 : (b₁.repr (b₂ 1)).support = {0, 1} := by
      ext i; fin_cases i <;> simp [b₂, b₁, e]
    have hsupp_repr : (b₂.repr ![(0 : ℚ), 1]).support = {0, 1} := by
      ext i; fin_cases i <;> simp [b₂, b₁, e]
    rw [ofBasis_apply, hsupp_f, IdempotentSemiring.tsum_singleton, hsupp_repr,
      IdempotentSemiring.tsum_insert, IdempotentSemiring.tsum_singleton, ofBasis_apply,
      ofBasis_apply, hsupp_b20, hsupp_b21, IdempotentSemiring.tsum_singleton,
      IdempotentSemiring.tsum_insert, IdempotentSemiring.tsum_singleton, ← add_assoc,
      IdempotentSemiring.add_self] at hval
    have hmin : w 0 + w 1 = MinTropical.trop ((1 : ℤ) : WithTop ℤ) := by
      apply MinTropical.untrop_injective
      change min ((1 : ℤ) : WithTop ℤ) ((2 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ)
      rw [← WithTop.coe_min]; decide
    rw [hmin] at hval
    have h21 : (2 : ℤ) = 1 := WithTop.coe_inj.mp (MinTropical.trop_injective hval)
    omega

/-- Non-vacuity and non-tautology witness for `IsPushforward` along the first-coordinate projection
`(Fin 2 → ℚ) →ₗ[ℚ] ℚ`: pushing forward `ofBasis (Pi.basisFun ℚ (Fin 2)) ![trop 1, trop 2]` yields
the prevaluation sending nonzero scalars to `trop 1`, while the prevaluation sending nonzero
scalars to `trop 2` is not a pushforward. -/
theorem exists_isPushforward_and_not_rat :
    ∃ (v : TropicalPrevaluation ℚ (Fin 2 → ℚ) (MinTropical (WithTop ℤ)))
      (π : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)
      (w₁ w₂ : TropicalPrevaluation ℚ ℚ (MinTropical (WithTop ℤ))),
      v.IsPushforward π w₁ ∧ ¬ v.IsPushforward π w₂ := by
  let b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  let c₁ : MinTropical (WithTop ℤ) := MinTropical.trop ((1 : ℤ) : WithTop ℤ)
  let c₂ : MinTropical (WithTop ℤ) := MinTropical.trop ((2 : ℤ) : WithTop ℤ)
  let v := ofBasis b ![c₁, c₂]
  let π : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 0
  let mkConst : MinTropical (WithTop ℤ) → TropicalPrevaluation ℚ ℚ (MinTropical (WithTop ℤ)) :=
    fun c ↦
      { toFun := fun x ↦ if x = 0 then 0 else c
        map_zero' := ite_eq_left rfl
        add_le_map_add' := fun x y ↦ by
          by_cases hxy : x + y = 0
          · rw [ite_eq_left hxy]; exact IdempotentSemiring.le_zero _
          · rw [ite_eq_right hxy]
            by_cases hx : x = 0
            · have hy : y ≠ 0 := fun hy0 ↦ hxy (by rw [hx, hy0, add_zero])
              rw [ite_eq_left hx, ite_eq_right hy, zero_add]
            · rw [ite_eq_right hx]; exact IdempotentSemiring.add_le_left _ _
        map_smul_ne_zero' := fun {a} ha x ↦ by
          simp only [smul_eq_mul, mul_eq_zero, ha, false_or] }
  let w₁ := mkConst c₁
  let w₂ := mkConst c₂
  refine ⟨v, π, w₁, w₂, ?_, ?_⟩
  · intro r g
    by_cases hg : g = 0
    · subst hg
      have hw10 : w₁ 0 = 0 := w₁.map_zero
      simp only [hw10, IdempotentSemiring.le_zero, true_iff]
      exact ⟨0, π.map_zero, by rw [v.map_zero]; exact IdempotentSemiring.le_zero r⟩
    · have hw1g : w₁ g = c₁ := ite_eq_right hg
      rw [hw1g]
      constructor
      · intro hr
        refine ⟨![g, 0], rfl, ?_⟩
        have hsupp : (b.repr ![g, 0]).support = {0} := by
          ext i; fin_cases i <;> simp [b, hg]
        rw [ofBasis_apply, hsupp, IdempotentSemiring.tsum_singleton]
        exact hr
      · rintro ⟨f, hπf, hrf⟩
        have h0mem : (0 : Fin 2) ∈ (b.repr f).support := by
          rw [Finsupp.mem_support_iff]
          simpa [b, show f 0 = π f from rfl, hπf] using hg
        exact hrf.trans (IdempotentSemiring.tsum_le_of_mem h0mem)
  · intro hpush
    have hw21 : w₂ 1 = c₂ := by
      change (if (1 : ℚ) = 0 then (0 : MinTropical (WithTop ℤ)) else c₂) = c₂
      exact ite_eq_right one_ne_zero
    have hle : c₂ ≤ w₂ 1 := le_of_eq hw21.symm
    rcases (hpush c₂ 1).mp hle with ⟨f, hπf, hrf⟩
    have h0mem : (0 : Fin 2) ∈ (b.repr f).support := by
      rw [Finsupp.mem_support_iff]
      simp [b, show f 0 = π f from rfl, hπf]
    have h21 : c₂ ≤ c₁ := hrf.trans (IdempotentSemiring.tsum_le_of_mem h0mem)
    have h21' : (2 : ℤ) ≤ 1 := WithTop.coe_le_coe.mp h21
    omega

end TropicalPrevaluation

namespace TropicalQuasivaluation

/-- Non-vacuity and non-tautology witness separating `TropicalQuasivaluation` from
`TropicalValuation` on `ℚ × ℚ` and `MvPolynomial Unit ℚ`. -/
theorem exists_quasivaluation_not_mul_and_valuation_rat :
    (∃ qv : TropicalQuasivaluation ℚ (ℚ × ℚ) (MinTropical (WithTop ℤ)),
        ¬ ∀ f g : ℚ × ℚ, qv (f * g) = qv f * qv g) ∧
      (∃ tv : TropicalValuation ℚ (MvPolynomial Unit ℚ) (MinTropical (WithTop ℤ)),
        tv (MvPolynomial.X ()) ≠ tv 1 ∧ tv (MvPolynomial.X ()) ≠ 0) := by
  let qv : TropicalQuasivaluation ℚ (ℚ × ℚ) (MinTropical (WithTop ℤ)) :=
    { toFun := fun x ↦ if x = 0 then 0 else 1
      map_zero' := ite_eq_left rfl
      add_le_map_add' := fun f g ↦ by
        by_cases hfg : f + g = 0
        · rw [ite_eq_left hfg]; exact IdempotentSemiring.le_zero _
        · rw [ite_eq_right hfg]
          by_cases hf : f = 0
          · have hg : g ≠ 0 := fun hg0 ↦ hfg (by rw [hf, hg0, add_zero])
            rw [ite_eq_left hf, ite_eq_right hg, zero_add]
          · rw [ite_eq_right hf]; exact IdempotentSemiring.add_le_left _ _
      map_smul_ne_zero' := fun {c} hc f ↦ by
        have hcf : c • f = 0 ↔ f = 0 :=
          ⟨fun h ↦ by simpa [Prod.ext_iff, hc] using h, fun h ↦ by rw [h, smul_zero]⟩
        simp only [hcf]
      map_one' := ite_eq_right one_ne_zero
      mul_le_map_mul' := fun f g ↦ by
        by_cases hfg : f * g = 0
        · rw [ite_eq_left hfg]; exact IdempotentSemiring.le_zero _
        · rw [ite_eq_right hfg, ite_eq_right (left_ne_zero_of_mul hfg),
            ite_eq_right (right_ne_zero_of_mul hfg), mul_one] }
  refine ⟨⟨qv, fun hmul ↦ ?_⟩, ⟨MvPolynomial.weightValuation ℚ (fun _ : Unit ↦ (1 : ℤ)), ?_, ?_⟩⟩
  · have h := hmul ((1 : ℚ), (0 : ℚ)) ((0 : ℚ), (1 : ℚ))
    have hprod : ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) = 0 := by ext <;> simp
    have h10 : ((1 : ℚ), (0 : ℚ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)
    have h01 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Prod.snd h0)
    change (if ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) = 0 then (0 : MinTropical (WithTop ℤ))
        else 1) =
      (if ((1 : ℚ), (0 : ℚ)) = 0 then 0 else 1) *
        (if ((0 : ℚ), (1 : ℚ)) = 0 then 0 else 1) at h
    rw [ite_eq_left hprod, ite_eq_right h10, ite_eq_right h01, mul_one] at h
    exact WithTop.top_ne_zero (congrArg MinTropical.untrop h)
  · rw [MvPolynomial.weightValuation_X, TropicalValuation.map_one]
    exact fun h ↦ by have := WithTop.coe_inj.mp (MinTropical.trop_injective h); omega
  · rw [MvPolynomial.weightValuation_X]; exact MinTropical.trop_coe_ne_zero 1

end TropicalQuasivaluation

namespace MvPolynomial

private theorem single_zero_ne_single_one :
    (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
  intro h; have := Finsupp.ext_iff.mp h 0; simp at this

private theorem single_ne_zero_fin_two (i : Fin 2) :
    (Finsupp.single i 1 : Fin 2 →₀ ℕ) ≠ 0 := by
  intro h; have := Finsupp.ext_iff.mp h i; simp at this

/-- Non-vacuity and non-tautology witness for `IsTropicalBasis` on `MvPolynomial (Fin 2) ℚ` over
`MinTropical (WithTop ℤ)`: `{X 0 + X 1}` is a tropical basis of `Ideal.span {X 0 + X 1}`, whereas
the ideal-generating set `G = {X 0 + X 1 + 1, X 0 + 2 * X 1 + 1}` is not a tropical basis of
`Ideal.span G`. -/
theorem exists_isTropicalBasis_and_not_rat :
    IsTropicalBasis (MinTropical (WithTop ℤ))
        (Ideal.span ({X (0 : Fin 2) + X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)))
        {X (0 : Fin 2) + X (1 : Fin 2)} ∧
      let g₁ : MvPolynomial (Fin 2) ℚ := X 0 + X 1 + 1
      let g₂ : MvPolynomial (Fin 2) ℚ := X 0 + 2 * X 1 + 1
      ¬ IsTropicalBasis (MinTropical (WithTop ℤ)) (Ideal.span {g₁, g₂}) {g₁, g₂} := by
  constructor
  · refine IsTropicalBasis.of_subset Ideal.subset_span fun ψ hψ ↦ ?_
    have hψ_lin : ψ ∈ tropBendingLocus (MinTropical (WithTop ℤ))
        (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) :=
      Set.mem_iInter₂.mp hψ _ (Set.mem_singleton _)
    let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
    let e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
    have hsupp_lin : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ).support = {e₀, e₁} := by
      ext m
      simp only [mem_support_iff, AddMonoidAlgebra.coeff_add,
        add_apply, coeff_X, Finset.mem_insert, Finset.mem_singleton,
        e₀, e₁]
      by_cases hm0 : m = Finsupp.single 0 1
      · subst hm0
        rw [ite_eq_left rfl, ite_eq_right single_zero_ne_single_one, add_zero]
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ one_ne_zero⟩
      · by_cases hm1 : m = Finsupp.single 1 1
        · subst hm1
          rw [ite_eq_right single_zero_ne_single_one.symm, ite_eq_left rfl, zero_add]
          exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ one_ne_zero⟩
        · rw [ite_eq_right hm0, ite_eq_right hm1, add_zero]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ False.elim (h.elim hm0 hm1)⟩
    rw [mem_tropBendingLocus_iff, hsupp_lin] at hψ_lin
    have h0_eq := hψ_lin e₀ (by simp)
    have h1_eq := hψ_lin e₁ (by simp)
    have herase0 : ({e₀, e₁} : Finset (Fin 2 →₀ ℕ)).erase e₀ = {e₁} := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hne, hmem⟩ ↦ hmem.resolve_left hne,
        fun hm ↦ ⟨hm ▸ single_zero_ne_single_one.symm, Or.inr hm⟩⟩
    have herase1 : ({e₀, e₁} : Finset (Fin 2 →₀ ℕ)).erase e₁ = {e₀} := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hne, hmem⟩ ↦ hmem.resolve_right hne,
        fun hm ↦ ⟨hm ▸ single_zero_ne_single_one, Or.inl hm⟩⟩
    rw [herase0, IdempotentSemiring.tsum_singleton, tropMonomialEval_single, pow_one] at h0_eq
    rw [herase1, IdempotentSemiring.tsum_singleton, tropMonomialEval_single, pow_one] at h1_eq
    have hψ01 : ψ 0 = ψ 1 := h1_eq.symm.trans h0_eq
    cases hval : MinTropical.untrop (ψ 0) with
    | top =>
      have hψ0 : ψ 0 = 0 := MinTropical.untrop_injective hval
      have hψ1 : ψ 1 = 0 := hψ01.symm.trans hψ0
      rw [mem_tropVariety_iff]; intro p hp
      have heval0 : eval (0 : Fin 2 → ℚ) p = 0 := by
        have hker : Ideal.span ({X 0 + X 1} : Set (MvPolynomial (Fin 2) ℚ)) ≤
            RingHom.ker (eval (0 : Fin 2 → ℚ)) := by
          rw [Ideal.span_le]; intro q hq; rw [Set.mem_singleton_iff.mp hq]; simp
        exact hker hp
      have h0_notMem : (0 : Fin 2 →₀ ℕ) ∉ p.support := by
        rw [mem_support_iff, not_not]
        simpa [eval_zero, constantCoeff_eq] using heval0
      have hall_zero : ∀ n ∈ p.support, tropMonomialEval ψ n = 0 := by
        intro n hn
        obtain ⟨i, hi⟩ : ∃ i : Fin 2, n i ≠ 0 := by
          by_contra hall
          push Not at hall
          have hn0 : n = 0 := Finsupp.ext fun i ↦ hall i
          exact h0_notMem (hn0 ▸ hn)
        have hψi : ψ i = 0 := by fin_cases i <;> assumption
        rw [tropMonomialEval_def, Finsupp.prod]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (by rw [hψi, zero_pow hi])
      rw [mem_tropBendingLocus_iff]; intro m _
      rw [IdempotentSemiring.tsum_eq_zero_iff.mpr hall_zero,
        IdempotentSemiring.tsum_eq_zero_iff.mpr fun n hn ↦
          hall_zero n (Finset.mem_of_mem_erase hn)]
    | coe g =>
      have hψ0 : ψ 0 = MinTropical.trop (g : WithTop ℤ) := MinTropical.untrop_injective hval
      let b : Fin 2 → MvPolynomial Unit ℚ := ![X (), -X ()]
      let tv := weightValuation ℚ (fun _ : Unit ↦ g)
      have hker : Ideal.span ({X 0 + X 1} : Set (MvPolynomial (Fin 2) ℚ)) ≤
          RingHom.ker (aeval b).toRingHom := by
        rw [Ideal.span_le]; intro q hq
        rw [Set.mem_singleton_iff.mp hq, SetLike.mem_coe, RingHom.mem_ker]
        change aeval b (X 0 + X 1) = 0; simp [b]
      have hvb : (fun s : Fin 2 ↦ tv (b s)) = ψ := by
        ext i
        fin_cases i
        · change tv (X ()) = ψ 0
          rw [weightValuation_X, hψ0]
        · change tv (-X ()) = ψ 1
          rw [TropicalValuation.map_neg, weightValuation_X, ← hψ01, hψ0]
      exact hvb ▸ tropVariety_antitone _ hker (tv.mem_tropVariety_ker_aeval b)
  · dsimp only
    set g₁ : MvPolynomial (Fin 2) ℚ := X 0 + X 1 + 1
    set g₂ : MvPolynomial (Fin 2) ℚ := X 0 + 2 * X 1 + 1
    intro hbasis
    let ψ : Fin 2 → MinTropical (WithTop ℤ) :=
      ![MinTropical.trop ((0 : ℤ) : WithTop ℤ), MinTropical.trop ((1 : ℤ) : WithTop ℤ)]
    have hsupp_eq : ∀ (c : ℚ), c ≠ 0 →
        (X 0 + C c * X 1 + 1 : MvPolynomial (Fin 2) ℚ).support =
          {Finsupp.single 0 1, Finsupp.single 1 1, 0} := by
      intro c hc; ext m
      simp only [mem_support_iff, AddMonoidAlgebra.coeff_add,
        add_apply, coeff_X, coeff_C_mul, coeff_one, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hm0 : m = Finsupp.single 0 1
      · subst hm0
        rw [ite_eq_left rfl, ite_eq_right single_zero_ne_single_one,
          ite_eq_right (single_ne_zero_fin_two 0), mul_zero, add_zero, add_zero]
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ one_ne_zero⟩
      · by_cases hm1 : m = Finsupp.single 1 1
        · subst hm1
          rw [ite_eq_right single_zero_ne_single_one.symm, ite_eq_left rfl,
            ite_eq_right (single_ne_zero_fin_two 1), mul_one, zero_add, add_zero]
          exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hc⟩
        · by_cases hmz : m = 0
          · subst hmz
            rw [ite_eq_right (single_ne_zero_fin_two 0).symm,
              ite_eq_right (single_ne_zero_fin_two 1).symm, ite_eq_left rfl, mul_zero,
              add_zero, zero_add]
            exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ one_ne_zero⟩
          · rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hmz,
              mul_zero, add_zero, add_zero]
            exact ⟨fun h ↦ absurd rfl h, fun h ↦ False.elim (h.elim hm0 fun h' ↦ h'.elim hm1 hmz)⟩
    have hbends : ∀ (c : ℚ), c ≠ 0 →
        ψ ∈ tropBendingLocus (MinTropical (WithTop ℤ)) (X 0 + C c * X 1 + 1) := by
      intro c hc
      rw [mem_tropBendingLocus_iff_zero_or_exists_ne_le, hsupp_eq c hc]
      intro m hm; right
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact ⟨0, by simp, (single_ne_zero_fin_two 0).symm, by simp [ψ]⟩
      · rcases Finset.mem_insert.mp hm' with rfl | hm''
        · refine ⟨0, by simp, (single_ne_zero_fin_two 1).symm, ?_⟩
          simp only [tropMonomialEval_zero, tropMonomialEval_single, pow_one, ψ,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact WithTop.coe_le_coe.mpr (by decide : (0 : ℤ) ≤ 1)
        · rw [Finset.mem_singleton.mp hm'']
          exact ⟨Finsupp.single 0 1, by simp, single_ne_zero_fin_two 0, by simp [ψ]⟩
    have hψg1 : ψ ∈ tropBendingLocus (MinTropical (WithTop ℤ)) g₁ := by
      simpa [g₁] using hbends 1 one_ne_zero
    have hψg2 : ψ ∈ tropBendingLocus (MinTropical (WithTop ℤ)) g₂ := by
      have h2 : (2 : MvPolynomial (Fin 2) ℚ) = C (2 : ℚ) := map_ofNat C 2 |>.symm
      simpa [g₂, h2] using hbends 2 (by norm_num)
    have hψ_var : ψ ∈ tropVariety (MinTropical (WithTop ℤ)) (Ideal.span {g₁, g₂}) := by
      rw [hbasis.mem_tropVariety_iff]; rintro g (rfl | rfl); exacts [hψg1, hψg2]
    have hX1_mem : (X 1 : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span {g₁, g₂} := by
      have hsub : g₂ - g₁ = X 1 := by dsimp only [g₁, g₂]; ring
      rw [← hsub]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have hψX1 := mem_tropVariety_iff.mp hψ_var (X 1) hX1_mem
    rw [mem_tropBendingLocus_iff] at hψX1
    have hsuppX1 : (X 1 : MvPolynomial (Fin 2) ℚ).support = {Finsupp.single 1 1} := by
      rw [X, support_monomial, ite_eq_right one_ne_zero]
    rw [hsuppX1] at hψX1
    have hbad := hψX1 (Finsupp.single 1 1) (Finset.mem_singleton_self _)
    rw [IdempotentSemiring.tsum_singleton, Finset.erase_singleton, IdempotentSemiring.tsum_empty,
      tropMonomialEval_single, pow_one] at hbad
    exact MinTropical.trop_coe_ne_zero 1 hbad

end MvPolynomial
