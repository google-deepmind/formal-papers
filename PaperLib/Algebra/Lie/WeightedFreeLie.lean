module

public import Mathlib.Algebra.Lie.Free
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Lie.Free.Grading

import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# Multi-Graded Free Lie Algebras and Finite-Dimensionality

This module develops arbitrary additive-monoid gradings of free Lie algebras over a commutative
ring, proves functoriality of iterated adjoint actions and weighted homogeneous pieces, and
establishes finite-dimensionality of homogeneous pieces for positively multi-graded generators
with finite weight fibers over a field.

## Main declarations

- `FreeLieAlgebra.wordWeight`, `FreeLieAlgebra.wordWeight_of`, `FreeLieAlgebra.wordWeight_mul`,
  `FreeLieAlgebra.wordWeight_ne_zero`: additive weight of a formal bracketed word in `FreeMagma G`.
- `FreeLieAlgebra.weightedSubmodule`, `FreeLieAlgebra.weightedSubmodule_def`,
  `FreeLieAlgebra.word_mem_weightedSubmodule`, `FreeLieAlgebra.of_mem_weightedSubmodule`,
  `FreeLieAlgebra.iSup_weightedSubmodule_eq_top`, `FreeLieAlgebra.weightedSubmodule_gradedBracket`,
  `FreeLieAlgebra.weightedSubmodule_iSupIndep`, `FreeLieAlgebra.isInternal_weightedSubmodule`,
  `FreeLieAlgebra.weightedGradedLieAlgebra`: internal `M`-grading of `FreeLieAlgebra R G` for any
  weight function `wt: G → M` into an additive commutative monoid `M`.
- `FreeLieAlgebra.ad_pow_map_hom`, `FreeLieAlgebra.ad_pow_mem_weightedSubmodule`,
  `FreeLieAlgebra.weightedSubmodule_map_lift_equiv`: functoriality of iterated adjoint actions and
  weighted homogeneous pieces under Lie homomorphisms and weight-preserving bijections.
- `FreeLieAlgebra.weightedSubmodule_zero_eq_bot`,
  `FreeLieAlgebra.finiteDimensional_weightedSubmodule`: vanishing of the degree-zero piece and
  finite-dimensionality of every multi-graded piece under positive weights with finite fibers.

Following N. Bourbaki,
*Lie Groups and Lie Algebras*, Chapter II, §2, and C. Reutenauer, *Free Lie Algebras*,
Oxford University Press, 1993, Chapter 0:

- `FreeLieAlgebra.wordWeight`, `FreeLieAlgebra.wordWeight_of`,
  `FreeLieAlgebra.wordWeight_mul`, `FreeLieAlgebra.weightedSubmodule`,
  `FreeLieAlgebra.weightedSubmodule_def`.
- `FreeLieAlgebra.word_mem_weightedSubmodule`,
  `FreeLieAlgebra.of_mem_weightedSubmodule`, `FreeLieAlgebra.iSup_weightedSubmodule_eq_top`,
  `FreeLieAlgebra.weightedSubmodule_gradedBracket`, `FreeLieAlgebra.weightedSubmodule_iSupIndep`,
  `FreeLieAlgebra.isInternal_weightedSubmodule`, `FreeLieAlgebra.weightedGradedLieAlgebra`.
- `FreeLieAlgebra.ad_pow_map_hom`,
  `FreeLieAlgebra.ad_pow_mem_weightedSubmodule`,
  `FreeLieAlgebra.weightedSubmodule_map_lift_equiv`.
- `FreeLieAlgebra.wordWeight_ne_zero`,
  `FreeLieAlgebra.weightedSubmodule_zero_eq_bot`,
  `FreeLieAlgebra.finiteDimensional_weightedSubmodule`.

## References

* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators DirectSum TensorProduct

namespace FreeLieAlgebra

section WeightedGrading

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Weight of a bracketed word in `FreeMagma G` under a monoid-valued weight function `wt : G → M`
on generators. -/
@[expose] def wordWeight {G M : Type*} [AddCommMonoid M] (wt : G → M) : FreeMagma G → M
  | .of g => wt g
  | .mul u v => wordWeight wt u + wordWeight wt v

/-- The weight of a single-letter word is the weight of that generator. -/
@[simp]
theorem wordWeight_of {G M : Type*} [AddCommMonoid M] (wt : G → M) (g : G) :
    wordWeight wt (FreeMagma.of g) = wt g := rfl

/-- The weight of a product of bracketed words is the sum of their weights. -/
@[simp]
theorem wordWeight_mul {G M : Type*} [AddCommMonoid M] (wt : G → M) (u v : FreeMagma G) :
    wordWeight wt (u * v) = wordWeight wt u + wordWeight wt v := rfl

/-- Homogeneous piece of degree `d` of `FreeLieAlgebra R G` with respect to `wt : G → M`, defined
as the `R`-span of all bracketed words of weight `d`. -/
noncomputable def weightedSubmodule (R : Type*) [CommRing R] {G M : Type*} [AddCommMonoid M]
    (wt : G → M) (d : M) : Submodule R (FreeLieAlgebra R G) :=
  Submodule.span R (TauCeti.FreeLieAlgebra.word R '' {w : FreeMagma G | wordWeight wt w = d})

/-- Defining word-span identity for `FreeLieAlgebra.weightedSubmodule`. -/
theorem weightedSubmodule_def (R : Type*) [CommRing R] {G M : Type*} [AddCommMonoid M]
    (wt : G → M) (d : M) :
    weightedSubmodule R wt d =
      Submodule.span R (TauCeti.FreeLieAlgebra.word R '' {w : FreeMagma G | wordWeight wt w = d}) :=
  by rw [weightedSubmodule]

/-- Every bracketed word lies in the weighted homogeneous piece of its weight. -/
theorem word_mem_weightedSubmodule (R : Type*) [CommRing R] {G M : Type*} [AddCommMonoid M]
    (wt : G → M) (w : FreeMagma G) :
    TauCeti.FreeLieAlgebra.word R w ∈ weightedSubmodule R wt (wordWeight wt w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- Every canonical generator lies in the weighted homogeneous piece of its weight. -/
theorem of_mem_weightedSubmodule (R : Type*) [CommRing R] {G M : Type*} [AddCommMonoid M]
    (wt : G → M) (g : G) :
    FreeLieAlgebra.of R g ∈ weightedSubmodule R wt (wt g) := by
  rw [← TauCeti.FreeLieAlgebra.word_of R g]
  exact word_mem_weightedSubmodule R wt (FreeMagma.of g)

/-- The weighted homogeneous pieces span the entire free Lie algebra. -/
theorem iSup_weightedSubmodule_eq_top (R : Type*) [CommRing R] {G M : Type*} [AddCommMonoid M]
    (wt : G → M) : (⨆ d : M, weightedSubmodule R wt d) = ⊤ := by
  apply top_unique
  rw [← TauCeti.FreeLieAlgebra.span_range_word R G, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact le_iSup (weightedSubmodule R wt) (wordWeight wt w) (word_mem_weightedSubmodule R wt w)

/-- Bracketing homogeneous elements adds their weights. -/
instance weightedSubmodule_gradedBracket (R : Type*) [CommRing R] {G M : Type*} [AddCommMonoid M]
    (wt : G → M) : SetLike.GradedBracket (weightedSubmodule R wt) (weightedSubmodule R wt) where
  bracket_mem := by
    intro i j x y hx hy
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (weightedSubmodule R wt (i + j)) _ _ (LieAlgebra.ad R _).toLinearMap ?_ x y hx hy
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    change ⁅TauCeti.FreeLieAlgebra.word R u, TauCeti.FreeLieAlgebra.word R v⁆ ∈
      weightedSubmodule R wt (i + j)
    rw [← TauCeti.FreeLieAlgebra.word_mul]
    have hu' : wordWeight wt u = i := hu
    have hv' : wordWeight wt v = j := hv
    simpa only [wordWeight_mul, hu', hv', vadd_eq_add] using
      word_mem_weightedSubmodule R wt (u * v)

private noncomputable def weightedLoopLift (R : Type*) [CommRing R] {G M : Type*}
    [AddCommMonoid M] (wt : G → M) :
    FreeLieAlgebra R G →ₗ⁅R⁆ LieAlgebra.loopAlgebra R M (FreeLieAlgebra R G) :=
  FreeLieAlgebra.lift R fun g ↦
    AddMonoidAlgebra.single (wt g) 1 ⊗ₜ[R] FreeLieAlgebra.of R g

private theorem weightedLoopLift_word (R : Type*) [CommRing R] {G M : Type*} [AddCommMonoid M]
    (wt : G → M) (w : FreeMagma G) :
    weightedLoopLift R wt (TauCeti.FreeLieAlgebra.word R w) =
      AddMonoidAlgebra.single (wordWeight wt w) 1 ⊗ₜ[R] TauCeti.FreeLieAlgebra.word R w := by
  induction w with
  | ih1 g => simp [weightedLoopLift]
  | ih2 u v hu hv =>
    rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie, hu, hv,
      LieAlgebra.ExtendScalars.bracket_tmul]
    simp only [AddMonoidAlgebra.single_mul_single, one_mul, wordWeight_mul]

private theorem weightedLoopLift_coeff (R : Type*) [CommRing R] {G M : Type*} [AddCommMonoid M]
    (wt : G → M) (d : M) {x : FreeLieAlgebra R G} (hx : x ∈ weightedSubmodule R wt d) :
    LieAlgebra.LoopAlgebra.toFinsupp R M (FreeLieAlgebra R G) (weightedLoopLift R wt x) =
      Finsupp.single d x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have hw' : wordWeight wt w = d := hw
    rw [weightedLoopLift_word, LieAlgebra.LoopAlgebra.toFinsupp_single_tmul, hw']
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, Finsupp.single_add]
  | smul r x _ hx => simp only [map_smul, hx, Finsupp.smul_single]

/-- Weighted homogeneous pieces of distinct degrees are independent over any commutative ring. -/
theorem weightedSubmodule_iSupIndep (R : Type*) [CommRing R] {G M : Type*} [AddCommMonoid M]
    (wt : G → M) : iSupIndep (weightedSubmodule R wt) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum d hd
  have h := congrArg (fun x ↦
    LieAlgebra.LoopAlgebra.toFinsupp R M (FreeLieAlgebra R G) (weightedLoopLift R wt x)) hsum
  simp only [map_sum, map_zero] at h
  have hsingle : (∑ e ∈ s, Finsupp.single e (v e)) = 0 := by
    calc (∑ e ∈ s, Finsupp.single e (v e))
        = ∑ e ∈ s, LieAlgebra.LoopAlgebra.toFinsupp R M (FreeLieAlgebra R G)
            (weightedLoopLift R wt (v e)) :=
          Finset.sum_congr rfl fun e he ↦ (weightedLoopLift_coeff R wt e (hv e he)).symm
      _ = 0 := h
  simpa [Finsupp.single_apply, hd] using
    congrArg (fun f : M →₀ FreeLieAlgebra R G ↦ f d) hsingle

/-- The weighted homogeneous pieces form an internal direct sum decomposition of
`FreeLieAlgebra R G`. -/
theorem isInternal_weightedSubmodule (R : Type*) [CommRing R] {G M : Type*} [AddCommMonoid M]
    [DecidableEq M] (wt : G → M) : DirectSum.IsInternal (weightedSubmodule R wt) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (weightedSubmodule_iSupIndep R wt) (iSup_weightedSubmodule_eq_top R wt)

/-- The `M`-graded Lie algebra structure on `FreeLieAlgebra R G` induced by `wt : G → M`. -/
noncomputable instance weightedGradedLieAlgebra (R : Type*) [CommRing R] {G M : Type*}
    [AddCommMonoid M] [DecidableEq M] (wt : G → M) :
    GradedLieAlgebra (weightedSubmodule R wt) where
  toGradedBracket := inferInstance
  toDecomposition := (isInternal_weightedSubmodule R wt).chooseDecomposition

/-- Any Lie algebra homomorphism intertwines iterated adjoint actions. -/
theorem ad_pow_map_hom {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') (x y : L) (n : ℕ) :
    f ((LieAlgebra.ad R L x ^ n) y) = (LieAlgebra.ad R L' (f x) ^ n) (f y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, LieHom.map_lie, ih,
      ← LieAlgebra.ad_apply (R := R) (L := L'), ← mul_apply_eq_comp, ← pow_succ']

/-- Iterated adjoint action of a degree-`d₁` element on a degree-`d₂` element lies in degree
`m • d₁ + d₂`. -/
theorem ad_pow_mem_weightedSubmodule {R G M : Type*} [CommRing R] [AddCommMonoid M]
    (wt : G → M) {x y : FreeLieAlgebra R G} {d₁ d₂ : M}
    (hx : x ∈ weightedSubmodule R wt d₁) (hy : y ∈ weightedSubmodule R wt d₂) (m : ℕ) :
    (LieAlgebra.ad R _ x ^ m) y ∈ weightedSubmodule R wt (m • d₁ + d₂) := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, succ_nsmul', add_assoc, ← vadd_eq_add]
    exact SetLike.GradedBracket.bracket_mem hx ih

/-- A weight-preserving bijection of generators induces an equality of weighted homogeneous pieces
under the lifted Lie homomorphism. -/
theorem weightedSubmodule_map_lift_equiv (R : Type*) [CommRing R] {G₁ G₂ M : Type*}
    [AddCommMonoid M] (wt₁ : G₁ → M) (wt₂ : G₂ → M) (e : G₁ ≃ G₂)
    (he : ∀ g : G₁, wt₂ (e g) = wt₁ g) (d : M) :
    Submodule.map (FreeLieAlgebra.lift R fun g ↦ FreeLieAlgebra.of R (e g)).toLinearMap
      (weightedSubmodule R wt₁ d) = weightedSubmodule R wt₂ d := by
  let φ := FreeLieAlgebra.lift R fun g : G₁ ↦ FreeLieAlgebra.of R (e g)
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, weightedSubmodule_def, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LieHom.coe_toLinearMap]
    have hmem : ∀ w : FreeMagma G₁,
        φ (TauCeti.FreeLieAlgebra.word R w) ∈ weightedSubmodule R wt₂ (wordWeight wt₁ w) := by
      intro w
      induction w with
      | ih1 g =>
        rw [TauCeti.FreeLieAlgebra.word_of, wordWeight_of, ← he g]
        simpa [φ] using of_mem_weightedSubmodule R wt₂ (e g)
      | ih2 u v hu hv =>
        rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie, wordWeight_mul, ← vadd_eq_add]
        exact SetLike.GradedBracket.bracket_mem hu hv
    exact hw ▸ hmem w
  · rw [weightedSubmodule_def, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    have hmem : ∀ w : FreeMagma G₂,
        ∃ u : FreeMagma G₁,
          wordWeight wt₁ u = wordWeight wt₂ w ∧
          φ (TauCeti.FreeLieAlgebra.word R u) = TauCeti.FreeLieAlgebra.word R w := by
      intro w
      induction w with
      | ih1 g =>
        refine ⟨FreeMagma.of (e.symm g), ?_, ?_⟩
        · simp [← he (e.symm g)]
        · rw [TauCeti.FreeLieAlgebra.word_of, TauCeti.FreeLieAlgebra.word_of]
          simp [φ]
      | ih2 u v hu hv =>
        obtain ⟨u', hu1, hu2⟩ := hu
        obtain ⟨v', hv1, hv2⟩ := hv
        exact ⟨u' * v', by simp [hu1, hv1], by simp [TauCeti.FreeLieAlgebra.word_mul, hu2, hv2]⟩
    obtain ⟨u, hu1, hu2⟩ := hmem w
    exact ⟨TauCeti.FreeLieAlgebra.word R u,
      (hu1.trans hw) ▸ word_mem_weightedSubmodule R wt₁ u, hu2⟩

/-- If every generator has nonzero multi-degree in `Q → ℕ`, then every bracketed word has nonzero
weight. -/
theorem wordWeight_ne_zero {Q G : Type*} (wt : G → (Q → ℕ))
    (hpos : ∀ g : G, wt g ≠ 0) (w : FreeMagma G) : wordWeight wt w ≠ 0 := by
  induction w with
  | ih1 g => exact hpos g
  | ih2 u v hu _ =>
    intro h0
    exact hu (funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun h0 i)).1)

/-- When every generator has nonzero weight in `Q → ℕ`, the degree-zero piece is trivial. -/
@[simp]
theorem weightedSubmodule_zero_eq_bot (R : Type*) [CommRing R] {Q G : Type*}
    (wt : G → (Q → ℕ)) (hpos : ∀ g : G, wt g ≠ 0) : weightedSubmodule R wt 0 = ⊥ := by
  rw [weightedSubmodule_def, Submodule.span_eq_bot]
  rintro x ⟨w, hw, rfl⟩
  exact False.elim (wordWeight_ne_zero wt hpos w hw)

private def boxFinset {Q : Type*} [Fintype Q] [DecidableEq Q] (d : Q → ℕ) : Finset (Q → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.Iic (d i)

@[simp]
private theorem mem_boxFinset {Q : Type*} [Fintype Q] [DecidableEq Q] {d e : Q → ℕ} :
    e ∈ boxFinset d ↔ e ≤ d := by
  simp [boxFinset, Pi.le_def]

/-- When every generator has nonzero multi-degree in `Q → ℕ` on a finite index type `Q` and each
weight fiber is finite, every weighted homogeneous piece of `FreeLieAlgebra K G` is
finite-dimensional over `K`. -/
theorem finiteDimensional_weightedSubmodule (K : Type*) [Field K] {Q G : Type*} [Finite Q]
    (wt : G → (Q → ℕ)) (hpos : ∀ g : G, wt g ≠ 0)
    (hfin : ∀ d : Q → ℕ, Finite {g : G // wt g = d}) (d : Q → ℕ) :
    FiniteDimensional K (weightedSubmodule K wt d) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  have hall : ∀ n : ℕ, ∀ d : Q → ℕ, (∑ i : Q, d i) = n →
      FiniteDimensional K (weightedSubmodule K wt d) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd
      by_cases hd0 : d = 0
      · subst hd0
        rw [weightedSubmodule_zero_eq_bot K wt hpos]
        infer_instance
      · let P : Finset ((Q → ℕ) × (Q → ℕ)) :=
          (boxFinset d ×ˢ boxFinset d).filter fun p ↦ p.1 + p.2 = d ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
        have hfin_gen : Set.Finite (FreeLieAlgebra.of K '' {g : G | wt g = d}) :=
          (Set.toFinite {g : G | wt g = d}).image _
        let S₁ : Submodule K (FreeLieAlgebra K G) :=
          Submodule.span K (FreeLieAlgebra.of K '' {g : G | wt g = d})
        let S₂ : Submodule K (FreeLieAlgebra K G) :=
          ⨆ p ∈ P, Submodule.map₂ (LieAlgebra.ad K _).toLinearMap
            (weightedSubmodule K wt p.1) (weightedSubmodule K wt p.2)
        let W : Submodule K (FreeLieAlgebra K G) := S₁ ⊔ S₂
        have hW_fin : Module.Finite K W := by
          have h1 : S₁.FG := Submodule.fg_span hfin_gen
          have h2 : S₂.FG := by
            refine Submodule.fg_biSup P _ fun p hp ↦ ?_
            simp only [P, Finset.mem_filter, Finset.mem_product, mem_boxFinset] at hp
            rcases hp with ⟨⟨_, _⟩, hpadd, hp1, hp2⟩
            have hdeg_pos : ∀ e : Q → ℕ, e ≠ 0 → 0 < ∑ i : Q, e i := fun e he ↦ by
              obtain ⟨i, hi⟩ := Function.ne_iff.mp he
              exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ i)).trans_lt' (Nat.pos_of_ne_zero hi)
            have h1p := hdeg_pos p.1 hp1
            have h2p := hdeg_pos p.2 hp2
            have hsum : (∑ i : Q, p.1 i) + (∑ i : Q, p.2 i) = n := by
              rw [← Finset.sum_add_distrib]
              exact (Finset.sum_congr rfl fun i _ ↦ congrFun hpadd i).trans hd
            have hfin1 := ih (∑ i : Q, p.1 i) (by omega) p.1 rfl
            have hfin2 := ih (∑ i : Q, p.2 i) (by omega) p.2 rfl
            exact (Module.Finite.iff_fg.mp hfin1).map₂ _ (Module.Finite.iff_fg.mp hfin2)
          exact Module.Finite.iff_fg.mpr (h1.sup h2)
        have hle : weightedSubmodule K wt d ≤ W := by
          rw [weightedSubmodule_def, Submodule.span_le]
          rintro _ ⟨w, hw, rfl⟩
          cases w with
          | of g =>
            exact Submodule.mem_sup_left
              (Submodule.subset_span ⟨g, hw, (TauCeti.FreeLieAlgebra.word_of K g).symm⟩)
          | mul u v =>
            refine Submodule.mem_sup_right ?_
            have hu_ne := wordWeight_ne_zero wt hpos u
            have hv_ne := wordWeight_ne_zero wt hpos v
            have huv : wordWeight wt u + wordWeight wt v = d := hw
            have hp : (wordWeight wt u, wordWeight wt v) ∈ P := by
              simp [P, show wordWeight wt u ≤ d from huv ▸ le_self_add,
                show wordWeight wt v ≤ d from huv ▸ le_add_self, huv, hu_ne, hv_ne]
            refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hp ?_)
            rw [show u.mul v = u * v from rfl, TauCeti.FreeLieAlgebra.word_mul,
              ← LieAlgebra.ad_apply (R := K), ← LieHom.coe_toLinearMap]
            exact Submodule.apply_mem_map₂ _
              (word_mem_weightedSubmodule K wt u) (word_mem_weightedSubmodule K wt v)
        exact Module.Finite.of_injective
          (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact hall (∑ i : Q, d i) d rfl

end WeightedGrading

end FreeLieAlgebra
