module

public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import PaperLib.RingTheory.StanleyReisner.Defs

import Mathlib.Data.Finsupp.PWO

/-!
# Monomial Ideals, Dickson's Minimal Basis, Monomial Operations, and Irreducible Decomposition

Over a commutative semiring `R` and variable index type `σ`, an ideal `I : Ideal (MvPolynomial σ R)`
is a monomial ideal (`MvPolynomial.IsMonomialIdeal`, imported from
`PaperLib.RingTheory.StanleyReisner.Defs`) when `monomial α 1 ∈ I` for every `f ∈ I` and every
`α ∈ f.support`. Building on `PaperLib.RingTheory.StanleyReisner.Defs`,
`PaperLib.RingTheory.Ideal.PrimaryDecomposition`, and Dickson's lemma
(`Finsupp.wellQuasiOrderedLE`),
this module develops the lattice-theoretic, multiplicative, colon-ideal, radical, minimal-basis, and
irreducible primary-decomposition theory of monomial ideals in `MvPolynomial σ R`.

## Main declarations

- `MvPolynomial.monomialUpperSet`, `MvPolynomial.idealOfUpperSet`,
  `MvPolynomial.monomialIdealOrderIso`: exponent upper sets and order isomorphism with monomial
  ideals.
- `MvPolynomial.span_monomial_image_mul_span_monomial_image`, `MvPolynomial.IsMonomialIdeal.mul`,
  `MvPolynomial.IsMonomialIdeal.pow`, `MvPolynomial.IsMonomialIdeal.colon_singleton_monomial`,
  `MvPolynomial.exponentRadical`, `MvPolynomial.IsMonomialIdeal.radical_eq_span_exponentRadical`,
  `MvPolynomial.IsMonomialIdeal.isSquarefreeMonomialIdeal_radical`: monomial products, powers,
  colons, and squarefree radicals.
- `MvPolynomial.minimalMonomialExponents`, `MvPolynomial.minimalMonomialFinset`,
  `MvPolynomial.IsMonomialIdeal.fg`, `MvPolynomial.IsMonomialIdeal.eq_minimalMonomialExponents_iff`:
  Dickson's minimal monomial basis and finite generation.
- `MvPolynomial.purePowerIdeal`, `MvPolynomial.IsMonomialIdeal.eq_or_eq_of_purePowerIdeal_eq_inf`,
  `MvPolynomial.isPPrimary_purePowerIdeal`,
  `MvPolynomial.IsMonomialIdeal.exists_finset_inf_purePowerIdeal`,
  `MvPolynomial.monomialWitnessIdeal`: pure variable-power primary ideals, finite irreducible
  monomial decomposition, and `Fin 2` witnesses.

## References

* Laia Amorós, Oleksandra Gasanova, Laura Jakobsson, *A machine learning approach to commutative
  algebra: Distinguishing table vs non-table ideals*, arXiv:2109.11417 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Exponent upper sets and order isomorphism with monomial ideals -/

section UpperSetBijection
variable {σ R : Type*} [CommSemiring R]
/-- Dominance of exponents implies monic monomial membership in any ideal: if `α ≤ β` and
`monomial α 1 ∈ I`, then `monomial β 1 ∈ I`. -/
theorem monomial_one_mem_of_le {I : Ideal (MvPolynomial σ R)} {α β : σ →₀ ℕ}
    (hαβ : α ≤ β) (hα : monomial α (1 : R) ∈ I) : monomial β (1 : R) ∈ I := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le hαβ
  have hmul : monomial (α + δ) (1 : R) = monomial δ 1 * monomial α 1 := by
    rw [monomial_mul_monomial, mul_one, add_comm]
  exact hmul.symm ▸ I.mul_mem_left (monomial δ 1) hα

/-- The monomial exponent upper set `{α : σ →₀ ℕ | monomial α 1 ∈ I}` of `I`. -/
def monomialUpperSet (I : Ideal (MvPolynomial σ R)) : UpperSet (σ →₀ ℕ) :=
  ⟨{α : σ →₀ ℕ | monomial α (1 : R) ∈ I}, fun _ _ hαβ hα ↦ monomial_one_mem_of_le hαβ hα⟩

/-- Definitional unfolding of `MvPolynomial.monomialUpperSet`. -/
lemma monomialUpperSet_def (I : Ideal (MvPolynomial σ R)) :
    monomialUpperSet I =
      ⟨{α : σ →₀ ℕ | monomial α (1 : R) ∈ I},
        fun _ _ hαβ hα ↦ monomial_one_mem_of_le hαβ hα⟩ := rfl

/-- Underlying set of `MvPolynomial.monomialUpperSet I`. -/
@[simp] lemma coe_monomialUpperSet (I : Ideal (MvPolynomial σ R)) :
    (monomialUpperSet I : Set (σ →₀ ℕ)) = {α : σ →₀ ℕ | monomial α (1 : R) ∈ I} := rfl

/-- Membership characterization of `MvPolynomial.monomialUpperSet I`:
`α ∈ monomialUpperSet I ↔ monomial α 1 ∈ I`. -/
@[simp, grind =] lemma mem_monomialUpperSet_iff {I : Ideal (MvPolynomial σ R)} {α : σ →₀ ℕ} :
    α ∈ monomialUpperSet I ↔ monomial α (1 : R) ∈ I := Iff.rfl

/-- Inclusion of ideals induces set inclusion on underlying `monomialUpperSet` carriers. -/
theorem monomialUpperSet_subset_of_le {I J : Ideal (MvPolynomial σ R)} (hIJ : I ≤ J) :
    (monomialUpperSet I : Set (σ →₀ ℕ)) ⊆ (monomialUpperSet J : Set (σ →₀ ℕ)) :=
  fun _ hα ↦ hIJ hα

/-- `monomialUpperSet` is antitone from `Ideal (MvPolynomial σ R)` to `UpperSet (σ →₀ ℕ)`. -/
theorem monomialUpperSet_anti :
    Antitone (monomialUpperSet : Ideal (MvPolynomial σ R) → UpperSet (σ →₀ ℕ)) :=
  fun _ _ hIJ ↦ monomialUpperSet_subset_of_le hIJ

/-- The monomial exponent upper set of `⊤` is `⊥` (the universal upper set). -/
@[simp, grind =] theorem monomialUpperSet_top :
    monomialUpperSet (⊤ : Ideal (MvPolynomial σ R)) = ⊥ :=
  UpperSet.ext (Set.eq_univ_of_forall fun _ ↦ mem_monomialUpperSet_iff.mpr Submodule.mem_top)

/-- Over `[Nontrivial R]`, the monomial exponent upper set of `⊥` is `⊤` (the empty upper set). -/
@[simp, grind =] theorem monomialUpperSet_bot [Nontrivial R] :
    monomialUpperSet (⊥ : Ideal (MvPolynomial σ R)) = ⊤ := by
  classical
  refine UpperSet.ext (Set.eq_empty_iff_forall_notMem.mpr fun α hα ↦ ?_)
  have hc := congrArg (fun p : MvPolynomial σ R ↦ p.coeff α)
    (Ideal.mem_bot.mp (mem_monomialUpperSet_iff.mp hα))
  rw [coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
  exact one_ne_zero hc

/-- The monomial exponent upper set of an ideal intersection `I ⊓ J` is the upper-set join
`monomialUpperSet I ⊔ monomialUpperSet J` (set intersection). -/
@[simp, grind =] theorem monomialUpperSet_inf (I J : Ideal (MvPolynomial σ R)) :
    monomialUpperSet (I ⊓ J) = monomialUpperSet I ⊔ monomialUpperSet J :=
  UpperSet.ext (Set.ext fun _ ↦ Submodule.mem_inf)

/-- Over `[Nontrivial R]`, binary join of monomial ideals maps to binary meet of upper sets. -/
theorem IsMonomialIdeal.monomialUpperSet_sup [Nontrivial R] {I J : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    monomialUpperSet (I ⊔ J) = monomialUpperSet I ⊓ monomialUpperSet J :=
  UpperSet.ext (Set.ext fun _ ↦ hI.monomial_mem_sup_iff hJ)

/-- For a monomial ideal `I`, `(monomialUpperSet I : Set _) ⊆ monomialUpperSet J ↔ I ≤ J`. -/
theorem IsMonomialIdeal.monomialUpperSet_subset_iff {I J : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) :
    (monomialUpperSet I : Set (σ →₀ ℕ)) ⊆ (monomialUpperSet J : Set (σ →₀ ℕ)) ↔ I ≤ J := by
  refine ⟨fun hsub ↦ ?_, monomialUpperSet_subset_of_le⟩
  rw [hI.eq_span_monomial, Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩; exact hsub hα

variable (R) in
/-- Monomial ideal `Ideal.span ((fun α ↦ monomial α 1) '' U)` associated to `U : UpperSet _`. -/
noncomputable def idealOfUpperSet (U : UpperSet (σ →₀ ℕ)) : Ideal (MvPolynomial σ R) :=
  Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' (U : Set (σ →₀ ℕ)))

variable (R) in
/-- Definitional unfolding of `MvPolynomial.idealOfUpperSet`. -/
lemma idealOfUpperSet_def (U : UpperSet (σ →₀ ℕ)) :
    idealOfUpperSet R U =
      Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' (U : Set (σ →₀ ℕ))) := rfl

variable (R) in
/-- For every exponent upper set `U`, `idealOfUpperSet R U` is a monomial ideal. -/
theorem isMonomialIdeal_idealOfUpperSet (U : UpperSet (σ →₀ ℕ)) :
    IsMonomialIdeal (idealOfUpperSet R U) :=
  isMonomialIdeal_span_monomial_image (U : Set (σ →₀ ℕ))

/-- `f ∈ idealOfUpperSet R U` iff every exponent in `f.support` belongs to `U`. -/
@[grind =] theorem mem_idealOfUpperSet_iff {U : UpperSet (σ →₀ ℕ)} {f : MvPolynomial σ R} :
    f ∈ idealOfUpperSet R U ↔ ∀ β ∈ f.support, β ∈ U := by
  rw [idealOfUpperSet_def, mem_ideal_span_monomial_image]
  exact forall₂_congr fun β _ ↦
    ⟨fun ⟨α, hα, hαβ⟩ ↦ U.upper hαβ hα, fun hβ ↦ ⟨β, hβ, le_rfl⟩⟩

/-- The monomial ideal associated to the empty upper set `⊤` is `⊥`. -/
@[simp, grind =] theorem idealOfUpperSet_top :
    idealOfUpperSet R (⊤ : UpperSet (σ →₀ ℕ)) = ⊥ := by
  rw [idealOfUpperSet_def, UpperSet.coe_top, Set.image_empty, Ideal.span_empty]

/-- The monomial ideal associated to the universal upper set `⊥` is `⊤`. -/
@[simp, grind =] theorem idealOfUpperSet_bot :
    idealOfUpperSet R (⊥ : UpperSet (σ →₀ ℕ)) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_idealOfUpperSet_iff.mpr fun _ _ ↦ UpperSet.mem_bot

/-- `idealOfUpperSet R` reverses the `UpperSet` order (preserving set inclusion). -/
theorem idealOfUpperSet_anti :
    Antitone (idealOfUpperSet R : UpperSet (σ →₀ ℕ) → Ideal (MvPolynomial σ R)) :=
  fun _ _ hUV ↦ Ideal.span_mono (Set.image_mono hUV)

/-- Every monomial ideal `I` satisfies `idealOfUpperSet R (monomialUpperSet I) = I`. -/
@[grind =] theorem IsMonomialIdeal.idealOfUpperSet_monomialUpperSet
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) :
    idealOfUpperSet R (monomialUpperSet I) = I :=
  hI.eq_span_monomial.symm
section Nontrivial
variable [Nontrivial R]
private lemma support_monomial_one (α : σ →₀ ℕ) : (monomial α (1 : R)).support = {α} := by
  classical rw [support_monomial, ite_eq_right one_ne_zero]

private lemma monomial_one_mem_span_monomial_image_iff {S : Set (σ →₀ ℕ)} {β : σ →₀ ℕ} :
    monomial β (1 : R) ∈ Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' S) ↔
      ∃ α ∈ S, α ≤ β := by
  rw [mem_ideal_span_monomial_image, support_monomial_one]; simp

/-- Over `[Nontrivial R]`, the exponent upper set of `idealOfUpperSet R U` is `U`. -/
@[simp, grind =] theorem monomialUpperSet_idealOfUpperSet (U : UpperSet (σ →₀ ℕ)) :
    monomialUpperSet (idealOfUpperSet R U) = U := by
  refine UpperSet.ext (Set.ext fun α ↦ ?_)
  rw [SetLike.mem_coe, mem_monomialUpperSet_iff, mem_idealOfUpperSet_iff, support_monomial_one]
  simp

/-- Over `[Nontrivial R]`, `idealOfUpperSet R U ≤ idealOfUpperSet R V ↔ V ≤ U`. -/
@[simp, grind =] theorem idealOfUpperSet_le_idealOfUpperSet_iff {U V : UpperSet (σ →₀ ℕ)} :
    idealOfUpperSet R U ≤ idealOfUpperSet R V ↔ V ≤ U := by
  refine ⟨fun h ↦ ?_, fun h ↦ idealOfUpperSet_anti h⟩
  rw [← monomialUpperSet_idealOfUpperSet (R := R) U,
    ← monomialUpperSet_idealOfUpperSet (R := R) V]
  exact monomialUpperSet_anti h

variable (σ R) in
/-- Bundled order isomorphism between monomial ideals of `MvPolynomial σ R` (ordered by inclusion)
and `(UpperSet (σ →₀ ℕ))ᵒᵈ` (which is `UpperSet (σ →₀ ℕ)` ordered by set inclusion) over any
nontrivial commutative semiring `R`. -/
noncomputable def monomialIdealOrderIso :
    {I : Ideal (MvPolynomial σ R) // IsMonomialIdeal I} ≃o (UpperSet (σ →₀ ℕ))ᵒᵈ where
  toFun I := OrderDual.toDual (monomialUpperSet I.val)
  invFun U := ⟨idealOfUpperSet R (OrderDual.ofDual U),
    isMonomialIdeal_idealOfUpperSet R (OrderDual.ofDual U)⟩
  left_inv I := Subtype.ext I.property.idealOfUpperSet_monomialUpperSet
  right_inv U := OrderDual.toDual.injective (monomialUpperSet_idealOfUpperSet (OrderDual.ofDual U))
  map_rel_iff' {I _} := I.property.monomialUpperSet_subset_iff

variable (σ R) in
/-- Definitional unfolding of `MvPolynomial.monomialIdealOrderIso`. -/
lemma monomialIdealOrderIso_def :
    monomialIdealOrderIso σ R =
      { toFun := fun I ↦ OrderDual.toDual (monomialUpperSet I.val)
        invFun := fun U ↦ ⟨idealOfUpperSet R (OrderDual.ofDual U),
          isMonomialIdeal_idealOfUpperSet R (OrderDual.ofDual U)⟩
        left_inv := fun I ↦ Subtype.ext I.property.idealOfUpperSet_monomialUpperSet
        right_inv := fun U ↦
          OrderDual.toDual.injective (monomialUpperSet_idealOfUpperSet (OrderDual.ofDual U))
        map_rel_iff' := fun {I _} ↦ I.property.monomialUpperSet_subset_iff } := rfl

/-- Forward evaluation formula for `MvPolynomial.monomialIdealOrderIso`. -/
@[simp, grind =] lemma monomialIdealOrderIso_apply
    (I : {I : Ideal (MvPolynomial σ R) // IsMonomialIdeal I}) :
    monomialIdealOrderIso σ R I = OrderDual.toDual (monomialUpperSet I.val) := rfl

/-- Inverse evaluation formula for `MvPolynomial.monomialIdealOrderIso`. -/
@[simp, grind =] lemma monomialIdealOrderIso_symm_apply (U : (UpperSet (σ →₀ ℕ))ᵒᵈ) :
    (monomialIdealOrderIso σ R).symm U =
      ⟨idealOfUpperSet R (OrderDual.ofDual U),
        isMonomialIdeal_idealOfUpperSet R (OrderDual.ofDual U)⟩ := rfl
end Nontrivial
end UpperSetBijection
/-! ### 2. Products, powers, monomial colons, and monomial radicals -/

section Operations
variable {σ R : Type*} [CommSemiring R]
/-- The product of two ideals spanned by sets of monic monomials is spanned by the monic monomials
indexed by pairwise exponent sums `Set.image2 (· + ·) S T`. -/
theorem span_monomial_image_mul_span_monomial_image (S T : Set (σ →₀ ℕ)) :
    Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' S) *
        Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) '' T) =
      Ideal.span ((fun γ : σ →₀ ℕ ↦ monomial γ (1 : R)) '' (Set.image2 (· + ·) S T)) := by
  rw [Ideal.span_mul_span]; congr 1; ext p
  simp only [Set.mem_mul, Set.mem_image, Set.mem_image2]
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨α + β, ⟨α, hα, β, hβ, rfl⟩, by rw [monomial_mul_monomial, mul_one]⟩
  · rintro ⟨_, ⟨α, hα, β, hβ, rfl⟩, rfl⟩
    exact ⟨monomial α 1, ⟨α, hα, rfl⟩, monomial β 1, ⟨β, hβ, rfl⟩,
      by rw [monomial_mul_monomial, mul_one]⟩

/-- The product of two monomial ideals is a monomial ideal. -/
theorem IsMonomialIdeal.mul {I J : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) : IsMonomialIdeal (I * J) := by
  obtain ⟨S, rfl⟩ := isMonomialIdeal_iff_exists_span.mp hI
  obtain ⟨T, rfl⟩ := isMonomialIdeal_iff_exists_span.mp hJ
  rw [span_monomial_image_mul_span_monomial_image]
  exact isMonomialIdeal_span_monomial_image _

/-- Every natural power `I ^ n` of a monomial ideal `I` is a monomial ideal. -/
theorem IsMonomialIdeal.pow {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (n : ℕ) :
    IsMonomialIdeal (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact isMonomialIdeal_top
  | succ _ ih => rw [pow_succ]; exact ih.mul hI

/-- Over `[Nontrivial R]`, `δ ∈ monomialUpperSet (I * J)` for monomial ideals `I, J` holds iff
there exist `α ∈ monomialUpperSet I` and `β ∈ monomialUpperSet J` with `α + β ≤ δ`. -/
theorem IsMonomialIdeal.mem_monomialUpperSet_mul_iff [Nontrivial R]
    {I J : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J)
    {δ : σ →₀ ℕ} :
    δ ∈ monomialUpperSet (I * J) ↔
      ∃ α ∈ monomialUpperSet I, ∃ β ∈ monomialUpperSet J, α + β ≤ δ := by
  rw [mem_monomialUpperSet_iff]
  conv_lhs => rw [hI.eq_span_monomial, hJ.eq_span_monomial,
    span_monomial_image_mul_span_monomial_image]
  rw [monomial_one_mem_span_monomial_image_iff]
  simp only [Set.mem_image2, Set.mem_ofPred_eq, mem_monomialUpperSet_iff]
  exact ⟨fun ⟨_, ⟨α, hα, β, hβ, rfl⟩, hle⟩ ↦ ⟨α, hα, β, hβ, hle⟩,
    fun ⟨α, hα, β, hβ, hle⟩ ↦ ⟨α + β, ⟨α, hα, β, hβ, rfl⟩, hle⟩⟩

/-- **Monomial colon formula.** For any monomial ideal `I` and exponent `γ : σ →₀ ℕ`,
`I.colon {monomial γ 1}` equals the monomial ideal spanned by `{monomial (α - γ) 1 | α ∈ E(I)}`. -/
theorem IsMonomialIdeal.colon_singleton_monomial {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (γ : σ →₀ ℕ) :
    I.colon ({monomial γ (1 : R)} : Set (MvPolynomial σ R)) =
      Ideal.span ((fun α : σ →₀ ℕ ↦ monomial (α - γ) (1 : R)) ''
        (monomialUpperSet I : Set (σ →₀ ℕ))) := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
    have hf_mon : monomial γ (1 : R) * f ∈ I := mul_comm f _ ▸ hf
    rw [← Set.image_image (g := fun β ↦ monomial β (1 : R)) (f := fun α ↦ α - γ),
      mem_ideal_span_monomial_image]
    intro β hβ
    have hsupp : γ + β ∈ (monomial γ (1 : R) * f).support := by
      rw [mem_support_iff, coeff_monomial_mul, one_mul]; exact mem_support_iff.mp hβ
    exact ⟨(γ + β) - γ, ⟨γ + β, mem_monomialUpperSet_iff.mpr (hI.mem_iff.mp hf_mon _ hsupp), rfl⟩,
      by rw [add_tsub_cancel_left]⟩
  · rintro _ ⟨α, hα, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial,
      one_mul]
    exact (monomialUpperSet I).upper (tsub_le_iff_right.mp le_rfl) hα

/-- Dividing a monomial ideal by a single monic monomial yields a monomial ideal. -/
theorem IsMonomialIdeal.isMonomialIdeal_colon_singleton_monomial {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (γ : σ →₀ ℕ) :
    IsMonomialIdeal (I.colon ({monomial γ (1 : R)} : Set (MvPolynomial σ R))) := by
  rw [hI.colon_singleton_monomial, ← Set.image_image (g := fun β ↦ monomial β (1 : R))
    (f := fun α ↦ α - γ)]
  exact isMonomialIdeal_span_monomial_image _

/-- Dividing a monomial ideal by an ideal spanned by any set of monic monomials yields a monomial
ideal. -/
theorem IsMonomialIdeal.isMonomialIdeal_colon_span_monomial {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (M : Set (σ →₀ ℕ)) :
    IsMonomialIdeal
      (I.colon ((Ideal.span ((fun γ : σ →₀ ℕ ↦ monomial γ (1 : R)) '' M) :
        Ideal (MvPolynomial σ R)) : Set (MvPolynomial σ R))) := by
  have heq :
      I.colon ((Ideal.span ((fun γ : σ →₀ ℕ ↦ monomial γ (1 : R)) '' M) :
          Ideal (MvPolynomial σ R)) : Set (MvPolynomial σ R)) =
        ⨅ γ : M, I.colon ({monomial γ.val (1 : R)} : Set (MvPolynomial σ R)) := by
    rw [Ideal.colon_span]; ext f
    simp only [Submodule.mem_colon, Ideal.mem_iInf, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Set.mem_singleton_iff, forall_eq, Subtype.forall]
  exact heq ▸ isMonomialIdeal_iInf fun γ ↦ hI.isMonomialIdeal_colon_singleton_monomial γ.val
end Operations
section ExponentRadical
variable {σ : Type*}
/-- Coordinatewise exponent truncation `α.mapRange (fun n ↦ min n 1) (by simp)`. -/
noncomputable def exponentRadical (α : σ →₀ ℕ) : σ →₀ ℕ :=
  α.mapRange (fun n ↦ min n 1) (by simp)

/-- Definitional unfolding of `MvPolynomial.exponentRadical`. -/
lemma exponentRadical_def (α : σ →₀ ℕ) :
    exponentRadical α = α.mapRange (fun n ↦ min n 1) (by simp) := rfl

/-- Coordinatewise evaluation of `MvPolynomial.exponentRadical α` at `i : σ` is `min (α i) 1`. -/
@[simp, grind =] lemma exponentRadical_apply (α : σ →₀ ℕ) (i : σ) :
    exponentRadical α i = min (α i) 1 := Finsupp.mapRange_apply

/-- The exponent radical of `0 : σ →₀ ℕ` is `0`. -/
@[simp, grind =] lemma exponentRadical_zero : exponentRadical (0 : σ →₀ ℕ) = 0 := by ext; simp

/-- Taking `MvPolynomial.exponentRadical` preserves the support of an exponent tuple. -/
@[simp, grind =] lemma support_exponentRadical (α : σ →₀ ℕ) :
    (exponentRadical α).support = α.support := by
  ext i; simp only [Finsupp.mem_support_iff, exponentRadical_apply]; omega

/-- Every exponent dominates its coordinatewise truncation: `exponentRadical α ≤ α`. -/
theorem exponentRadical_le (α : σ →₀ ℕ) : exponentRadical α ≤ α :=
  fun i ↦ min_le_left (α i) 1

/-- `MvPolynomial.exponentRadical` is idempotent. -/
@[simp, grind =] theorem exponentRadical_idem (α : σ →₀ ℕ) :
    exponentRadical (exponentRadical α) = exponentRadical α := by
  ext i; simp only [exponentRadical_apply]; omega
end ExponentRadical
section ExponentRadicalPoly
variable {σ R : Type*} [CommSemiring R]
/-- `monomial (exponentRadical α) 1 = squarefreeMonomial R α.support`. -/
theorem monomial_exponentRadical_eq_squarefreeMonomial (α : σ →₀ ℕ) :
    monomial (exponentRadical α) (1 : R) = squarefreeMonomial R α.support := by
  classical
  rw [squarefreeMonomial_eq_monomial]
  refine congrArg (fun β ↦ monomial β (1 : R)) (Finsupp.ext fun i ↦ ?_)
  have hsum : (∑ j ∈ α.support, Finsupp.single j 1) i =
      ∑ j ∈ α.support, (Finsupp.single j 1 : σ →₀ ℕ) i :=
    map_sum (FunLike.evalLinearMap ℕ (σ →₀ ℕ) i) _ α.support
  rw [exponentRadical_apply, hsum]
  by_cases hi : i ∈ α.support
  · rw [Finset.sum_eq_single i (fun _ _ hji ↦ Finsupp.single_eq_of_ne hji.symm)
      (fun hnot ↦ False.elim (hnot hi)), Finsupp.single_eq_same]
    exact min_eq_right (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  · rw [Finset.sum_eq_zero fun _ hj ↦ Finsupp.single_eq_of_ne (fun hji : i = _ ↦ hi (hji ▸ hj))]
    simp [Finsupp.notMem_support_iff.mp hi]

private lemma isSquarefreeMonomialIdeal_span_exponentRadical (S : Set (σ →₀ ℕ)) :
    IsSquarefreeMonomialIdeal
      (Ideal.span ((fun α : σ →₀ ℕ ↦ monomial (exponentRadical α) (1 : R)) '' S)) := by
  rw [isSquarefreeMonomialIdeal_iff]
  refine ⟨Finsupp.support '' S, ?_⟩
  rw [Set.image_image]; congr 1; ext p; simp only [Set.mem_image]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    by rw [monomial_exponentRadical_eq_squarefreeMonomial]
end ExponentRadicalPoly
section MonomialRadical
variable {σ R : Type*} [CommRing R] [IsReduced R]
/-- **Monomial radical formula.** Over `[CommRing R] [IsReduced R]`, `I.radical` for any monomial
ideal `I` is spanned by `{monomial (exponentRadical α) 1 | α ∈ monomialUpperSet I}`. -/
theorem IsMonomialIdeal.radical_eq_span_exponentRadical {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) :
    I.radical =
      Ideal.span ((fun α : σ →₀ ℕ ↦ monomial (exponentRadical α) (1 : R)) ''
        (monomialUpperSet I : Set (σ →₀ ℕ))) := by
  set K : Ideal (MvPolynomial σ R) :=
    Ideal.span ((fun α : σ →₀ ℕ ↦ monomial (exponentRadical α) (1 : R)) ''
      (monomialUpperSet I : Set (σ →₀ ℕ)))
  have hK_sqf : IsSquarefreeMonomialIdeal K := isSquarefreeMonomialIdeal_span_exponentRadical _
  have hIK : I ≤ K := by
    rw [hI.eq_span_monomial, Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩
    exact monomial_one_mem_of_le (exponentRadical_le α) (Ideal.subset_span ⟨α, hα, rfl⟩)
  refine le_antisymm ((Ideal.radical_mono hIK).trans hK_sqf.isRadical.radical.le)
    (Ideal.span_le.mpr ?_)
  rintro _ ⟨α, hα, rfl⟩
  let m : ℕ := 1 + ∑ i ∈ α.support, α i
  have hle : α ≤ m • exponentRadical α := fun i ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, exponentRadical_apply]
    by_cases hi : i ∈ α.support
    · rw [min_eq_right (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)), mul_one]
      have hterm : α i ≤ ∑ j ∈ α.support, α j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      omega
    · simp [Finsupp.notMem_support_iff.mp hi]
  have hpow : monomial (exponentRadical α) (1 : R) ^ m = monomial (m • exponentRadical α) 1 := by
    induction m with
    | zero => rw [pow_zero, zero_smul, one_def]
    | succ _ ih => rw [pow_succ, ih, monomial_mul_monomial, mul_one, succ_nsmul, add_comm]
  refine Ideal.mem_radical_iff.mpr ⟨m, ?_⟩
  change monomial (exponentRadical α) (1 : R) ^ m ∈ I
  exact hpow ▸ (monomialUpperSet I).upper hle hα

/-- Over `[CommRing R] [IsReduced R]`, `I.radical` of a monomial ideal is squarefree monomial. -/
theorem IsMonomialIdeal.isSquarefreeMonomialIdeal_radical {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) : IsSquarefreeMonomialIdeal I.radical :=
  hI.radical_eq_span_exponentRadical ▸ isSquarefreeMonomialIdeal_span_exponentRadical _

/-- Over `[CommRing R] [IsReduced R]`, `I.radical` of a monomial ideal is a monomial ideal. -/
theorem IsMonomialIdeal.isMonomialIdeal_radical {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) : IsMonomialIdeal I.radical :=
  hI.isSquarefreeMonomialIdeal_radical.isMonomialIdeal
end MonomialRadical
/-! ### 3. Dickson's minimal monomial basis theorem -/

section DicksonBasis
variable {σ R : Type*} [CommSemiring R]
/-- Minimal monomial exponents (Dickson basis exponents) `{α | Minimal (· ∈ monomialUpperSet I) α}`
of `I : Ideal (MvPolynomial σ R)`. -/
def minimalMonomialExponents (I : Ideal (MvPolynomial σ R)) : Set (σ →₀ ℕ) :=
  {α : σ →₀ ℕ | Minimal (· ∈ monomialUpperSet I) α}

/-- Definitional unfolding of `MvPolynomial.minimalMonomialExponents`. -/
lemma minimalMonomialExponents_def (I : Ideal (MvPolynomial σ R)) :
    minimalMonomialExponents I = {α : σ →₀ ℕ | Minimal (· ∈ monomialUpperSet I) α} := rfl

/-- Membership characterization of `MvPolynomial.minimalMonomialExponents I`:
`α ∈ minimalMonomialExponents I ↔ Minimal (· ∈ monomialUpperSet I) α`. -/
@[simp, grind =]
lemma mem_minimalMonomialExponents_iff {I : Ideal (MvPolynomial σ R)} {α : σ →₀ ℕ} :
    α ∈ minimalMonomialExponents I ↔ Minimal (· ∈ monomialUpperSet I) α := Iff.rfl

/-- Every minimal monomial exponent of `I` belongs to `monomialUpperSet I`. -/
theorem minimalMonomialExponents_subset_monomialUpperSet (I : Ideal (MvPolynomial σ R)) :
    minimalMonomialExponents I ⊆ (monomialUpperSet I : Set (σ →₀ ℕ)) :=
  fun _ hα ↦ hα.prop

/-- `minimalMonomialExponents I` is an antichain with respect to coordinatewise order `≤`. -/
theorem isAntichain_minimalMonomialExponents (I : Ideal (MvPolynomial σ R)) :
    IsAntichain (· ≤ ·) (minimalMonomialExponents I) :=
  fun _ hα _ hβ hne hle ↦ hne (hβ.eq_of_le hα.prop hle)

/-- Every `β ∈ monomialUpperSet I` dominates at least one `α ∈ minimalMonomialExponents I`. -/
theorem exists_minimalMonomialExponents_le {I : Ideal (MvPolynomial σ R)} {β : σ →₀ ℕ}
    (hβ : β ∈ monomialUpperSet I) : ∃ α ∈ minimalMonomialExponents I, α ≤ β := by
  obtain ⟨α, hαβ, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ monomialUpperSet I) β hβ
  exact ⟨α, hmin, hαβ⟩

/-- Every monomial ideal `I` is spanned by `{monomial α 1 | α ∈ minimalMonomialExponents I}`. -/
theorem IsMonomialIdeal.eq_span_minimalMonomialExponents {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) :
    I = Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' minimalMonomialExponents I) := by
  refine le_antisymm ?_ ?_
  swap; · rw [Ideal.span_le]; rintro _ ⟨_, hα, rfl⟩; exact hα.prop
  conv_lhs => rw [hI.eq_span_monomial]
  rw [Ideal.span_le]; rintro _ ⟨β, hβ, rfl⟩
  obtain ⟨α, hα, hαβ⟩ := exists_minimalMonomialExponents_le hβ
  exact monomial_one_mem_of_le hαβ (Ideal.subset_span ⟨α, hα, rfl⟩)

section FiniteVars
variable [Finite σ]

/-- **Dickson's lemma for minimal monomial exponents.** When `[Finite σ]`,
`minimalMonomialExponents I` is finite. -/
theorem finite_minimalMonomialExponents (I : Ideal (MvPolynomial σ R)) :
    (minimalMonomialExponents I).Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain (isAntichain_minimalMonomialExponents I)

/-- Bundled `Finset` of minimal monomial exponents of `I` when `[Finite σ]`. -/
noncomputable def minimalMonomialFinset (I : Ideal (MvPolynomial σ R)) : Finset (σ →₀ ℕ) :=
  (finite_minimalMonomialExponents I).toFinset

/-- Definitional unfolding of `MvPolynomial.minimalMonomialFinset`. -/
lemma minimalMonomialFinset_def (I : Ideal (MvPolynomial σ R)) :
    minimalMonomialFinset I = (finite_minimalMonomialExponents I).toFinset := rfl

/-- Coercion of `MvPolynomial.minimalMonomialFinset I` to `Set (σ →₀ ℕ)` is
`minimalMonomialExponents I`. -/
@[simp] lemma coe_minimalMonomialFinset (I : Ideal (MvPolynomial σ R)) :
    (minimalMonomialFinset I : Set (σ →₀ ℕ)) = minimalMonomialExponents I :=
  Set.Finite.coe_toFinset _

/-- Membership characterization of `MvPolynomial.minimalMonomialFinset I`. -/
@[simp, grind =] lemma mem_minimalMonomialFinset_iff {I : Ideal (MvPolynomial σ R)} {α : σ →₀ ℕ} :
    α ∈ minimalMonomialFinset I ↔ α ∈ minimalMonomialExponents I :=
  Set.Finite.mem_toFinset _

/-- When `[Finite σ]`, `I` is spanned by `minimalMonomialFinset I`. -/
theorem IsMonomialIdeal.eq_span_minimalMonomialFinset {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) :
    I = Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) ''
      (minimalMonomialFinset I : Set (σ →₀ ℕ))) := by
  rw [coe_minimalMonomialFinset, ← hI.eq_span_minimalMonomialExponents]

/-- **Dickson finite-generation theorem.** Every monomial ideal in finitely many variables `σ` over
an arbitrary commutative semiring `R` is finitely generated. -/
theorem IsMonomialIdeal.fg {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) : I.FG := by
  classical
  exact ⟨(minimalMonomialFinset I).image (fun α ↦ monomial α (1 : R)),
    by rw [Finset.coe_image, ← hI.eq_span_minimalMonomialFinset]⟩
end FiniteVars

section Uniqueness
variable [Nontrivial R]

/-- Over `[Nontrivial R]`, any exponent set `B` spanning `I` contains
`minimalMonomialExponents I`. -/
theorem IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
    {I : Ideal (MvPolynomial σ R)} {B : Set (σ →₀ ℕ)}
    (hB : I = Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) '' B)) :
    minimalMonomialExponents I ⊆ B := fun α hα ↦ by
  have hmem : monomial α (1 : R) ∈ Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) '' B) :=
    hB ▸ hα.prop
  obtain ⟨β, hβB, hβα⟩ := monomial_one_mem_span_monomial_image_iff.mp hmem
  exact hα.eq_of_le (mem_monomialUpperSet_iff.mpr (hB.symm ▸ Ideal.subset_span ⟨β, hβB, rfl⟩))
    hβα ▸ hβB

/-- **Uniqueness of minimal monomial generating sets.** Over `[Nontrivial R]`,
`B = minimalMonomialExponents I` iff `B` is an antichain whose monic monomials span `I`. -/
theorem IsMonomialIdeal.eq_minimalMonomialExponents_iff {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) {B : Set (σ →₀ ℕ)} :
    B = minimalMonomialExponents I ↔
      IsAntichain (· ≤ ·) B ∧
        I = Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) '' B) := by
  refine ⟨by rintro rfl; exact ⟨isAntichain_minimalMonomialExponents I,
    hI.eq_span_minimalMonomialExponents⟩, fun ⟨hanti, hspan⟩ ↦ ?_⟩
  have hmin_sub := IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hspan
  refine Set.Subset.antisymm (fun β hβB ↦ ?_) hmin_sub
  have hβI : β ∈ monomialUpperSet I :=
    mem_monomialUpperSet_iff.mpr (hspan.symm ▸ Ideal.subset_span ⟨β, hβB, rfl⟩)
  obtain ⟨α, hαmin, hαβ⟩ := exists_minimalMonomialExponents_le hβI
  by_cases hαeq : α = β
  · exact hαeq ▸ hαmin
  · exact False.elim (hanti (hmin_sub hαmin) hβB hαeq hαβ)
end Uniqueness
end DicksonBasis

/-! ### 4. Pure variable-power ideals and irreducible primary decomposition -/

section PurePowerIdeals
variable {σ : Type*}

section Semiring
variable (R : Type*) [CommSemiring R]

/-- Pure variable-power ideal `Ideal.span ((fun i ↦ X i ^ a i) '' a.support)` of `a : σ →₀ ℕ`. -/
noncomputable def purePowerIdeal (a : σ →₀ ℕ) : Ideal (MvPolynomial σ R) :=
  Ideal.span ((fun i : σ ↦ X i ^ a i) '' (a.support : Set σ))

/-- Definitional unfolding of `MvPolynomial.purePowerIdeal`. -/
lemma purePowerIdeal_def (a : σ →₀ ℕ) :
    purePowerIdeal R a = Ideal.span ((fun i : σ ↦ X i ^ a i) '' (a.support : Set σ)) := rfl

/-- The pure variable-power ideal of the zero exponent tuple `0 : σ →₀ ℕ` is `⊥`. -/
@[simp, grind =] lemma purePowerIdeal_zero : purePowerIdeal R (0 : σ →₀ ℕ) = ⊥ := by
  rw [purePowerIdeal_def, Finsupp.support_zero, Finset.coe_empty, Set.image_empty, Ideal.span_empty]

private lemma purePowerIdeal_eq_span_monomial (a : σ →₀ ℕ) :
    purePowerIdeal R a =
      Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) ''
        ((fun i : σ ↦ Finsupp.single i (a i)) '' (a.support : Set σ))) := by
  rw [purePowerIdeal_def, Set.image_image]; congr 1; ext p; simp [X_pow_eq_monomial]

/-- Every pure variable-power ideal `purePowerIdeal R a` is a monomial ideal. -/
theorem isMonomialIdeal_purePowerIdeal (a : σ →₀ ℕ) :
    IsMonomialIdeal (purePowerIdeal R a) :=
  purePowerIdeal_eq_span_monomial R a ▸ isMonomialIdeal_span_monomial_image _
variable {R}

/-- `f ∈ purePowerIdeal R a ↔ ∀ m ∈ f.support, ∃ i ∈ a.support, a i ≤ m i`. -/
@[grind =] theorem mem_purePowerIdeal_iff {a : σ →₀ ℕ} {f : MvPolynomial σ R} :
    f ∈ purePowerIdeal R a ↔ ∀ m ∈ f.support, ∃ i ∈ a.support, a i ≤ m i := by
  rw [purePowerIdeal_eq_span_monomial, mem_ideal_span_monomial_image]
  exact forall₂_congr fun _ _ ↦ by
    simp only [Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and, Finsupp.single_le_iff]

section Nontrivial
variable [Nontrivial R]

/-- Over `[Nontrivial R]`, `monomial β 1 ∈ purePowerIdeal R a ↔ ∃ i ∈ a.support, a i ≤ β i`. -/
@[grind =] theorem monomial_one_mem_purePowerIdeal_iff {a β : σ →₀ ℕ} :
    monomial β (1 : R) ∈ purePowerIdeal R a ↔ ∃ i ∈ a.support, a i ≤ β i := by
  rw [mem_purePowerIdeal_iff, support_monomial_one]; simp

/-- Over `[Nontrivial R]`, `β ∈ monomialUpperSet (purePowerIdeal R a) ↔ ∃ i ∈ a.support, a i ≤ β i`.
-/
@[grind =] theorem mem_monomialUpperSet_purePowerIdeal_iff {a β : σ →₀ ℕ} :
    β ∈ monomialUpperSet (purePowerIdeal R a) ↔ ∃ i ∈ a.support, a i ≤ β i :=
  monomial_one_mem_purePowerIdeal_iff

variable (R) in
/-- Over `[Nontrivial R]`, every pure variable-power ideal `purePowerIdeal R a` is proper. -/
theorem purePowerIdeal_ne_top (a : σ →₀ ℕ) : purePowerIdeal R a ≠ ⊤ := fun htop ↦ by
  have h0 : (0 : σ →₀ ℕ) ∈ monomialUpperSet (purePowerIdeal R a) :=
    mem_monomialUpperSet_iff.mpr (htop ▸ Submodule.mem_top)
  obtain ⟨i, hi, hle⟩ := mem_monomialUpperSet_purePowerIdeal_iff.mp h0
  exact Finsupp.mem_support_iff.mp hi (Nat.le_zero.mp hle)

/-- **Meet-irreducibility among monomial ideals.** Over `[Nontrivial R]`, if `I₁, I₂` are monomial
ideals with `purePowerIdeal R a = I₁ ⊓ I₂`, then `purePowerIdeal R a = I₁` or `= I₂`. -/
theorem IsMonomialIdeal.eq_or_eq_of_purePowerIdeal_eq_inf {a : σ →₀ ℕ}
    {I₁ I₂ : Ideal (MvPolynomial σ R)} (h₁ : IsMonomialIdeal I₁) (h₂ : IsMonomialIdeal I₂)
    (heq : purePowerIdeal R a = I₁ ⊓ I₂) :
    purePowerIdeal R a = I₁ ∨ purePowerIdeal R a = I₂ := by
  by_contra! hne
  obtain ⟨β₁, hβ₁I, hβ₁not⟩ := Set.not_subset.mp fun hsub ↦
    hne.1 (le_antisymm (heq.trans_le inf_le_left) (h₁.monomialUpperSet_subset_iff.mp hsub))
  obtain ⟨β₂, hβ₂I, hβ₂not⟩ := Set.not_subset.mp fun hsub ↦
    hne.2 (le_antisymm (heq.trans_le inf_le_right) (h₂.monomialUpperSet_subset_iff.mp hsub))
  rw [SetLike.mem_coe, mem_monomialUpperSet_purePowerIdeal_iff] at hβ₁not hβ₂not
  push Not at hβ₁not hβ₂not
  have hβq : β₁ ⊔ β₂ ∈ monomialUpperSet (purePowerIdeal R a) := by
    rw [heq, monomialUpperSet_inf]
    exact ⟨(monomialUpperSet I₁).upper le_sup_left hβ₁I,
      (monomialUpperSet I₂).upper le_sup_right hβ₂I⟩
  obtain ⟨i, hi, hai⟩ := mem_monomialUpperSet_purePowerIdeal_iff.mp hβq
  exact absurd hai (not_le_of_gt (max_lt (hβ₁not i hi) (hβ₂not i hi)))
end Nontrivial
private lemma monomial_one_eq_finset_inf_purePowerIdeal (α : σ →₀ ℕ) :
    Ideal.span ({monomial α (1 : R)} : Set (MvPolynomial σ R)) =
      α.support.inf (fun i ↦ purePowerIdeal R (Finsupp.single i (α i))) := by
  ext f
  rw [← Set.image_singleton (f := fun β : σ →₀ ℕ ↦ monomial β (1 : R)),
    mem_ideal_span_monomial_image, Submodule.mem_finsetInf]
  simp only [Set.mem_singleton_iff, exists_eq_left, mem_purePowerIdeal_iff]
  refine ⟨fun hf i hi m hm ↦ ?_, fun hf m hm ↦ (Finsupp.le_iff _ _).mpr fun i hi ↦ ?_⟩
  · refine ⟨i, by rw [Finsupp.support_single i (Finsupp.mem_support_iff.mp hi)]; simp, ?_⟩
    rw [Finsupp.single_eq_same]; exact hf m hm i
  · obtain ⟨j, hj, hle⟩ := hf i hi m hm
    rw [Finsupp.support_single i (Finsupp.mem_support_iff.mp hi), Finset.mem_singleton] at hj
    subst hj; rwa [Finsupp.single_eq_same] at hle

private noncomputable def minNonzeroFinsupp (a b : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.zipWith (fun x y ↦ if x = 0 then y else if y = 0 then x else min x y) (by simp) a b

private lemma purePowerIdeal_sup (a b : σ →₀ ℕ) :
    purePowerIdeal R a ⊔ purePowerIdeal R b = purePowerIdeal R (minNonzeroFinsupp a b) := by
  have hc_iff (i : σ) (n : ℕ) :
      (i ∈ (minNonzeroFinsupp a b).support ∧ minNonzeroFinsupp a b i ≤ n) ↔
        (i ∈ a.support ∧ a i ≤ n) ∨ (i ∈ b.support ∧ b i ≤ n) := by
    simp only [Finsupp.mem_support_iff, minNonzeroFinsupp, Finsupp.zipWith_apply]
    by_cases ha : a i = 0 <;> by_cases hb : b i = 0 <;> simp [ha, hb, min_le_iff]
  rw [purePowerIdeal_eq_span_monomial R a, purePowerIdeal_eq_span_monomial R b,
    ← Ideal.span_union, ← Set.image_union]; ext f
  rw [mem_ideal_span_monomial_image, mem_purePowerIdeal_iff]
  refine forall₂_congr fun m _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩), hle⟩
    · exact ⟨i, (hc_iff i (m i)).mpr (Or.inl ⟨hi, Finsupp.single_le_iff.mp hle⟩)⟩
    · exact ⟨i, (hc_iff i (m i)).mpr (Or.inr ⟨hi, Finsupp.single_le_iff.mp hle⟩)⟩
  · rintro ⟨i, hi⟩
    rcases (hc_iff i (m i)).mp hi with ⟨hia, hle⟩ | ⟨hib, hle⟩
    · exact ⟨Finsupp.single i (a i), Or.inl ⟨i, hia, rfl⟩, Finsupp.single_le_iff.mpr hle⟩
    · exact ⟨Finsupp.single i (b i), Or.inr ⟨i, hib, rfl⟩, Finsupp.single_le_iff.mpr hle⟩

private lemma IsMonomialIdeal.sup_inf_left {I J K : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) (hK : IsMonomialIdeal K) :
    I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  refine ((hI.sup (hJ.inf hK)).ext_iff ((hI.sup hJ).inf (hI.sup hK))).mpr fun m ↦ ?_
  rw [hI.monomial_mem_sup_iff (hJ.inf hK), Submodule.mem_inf, Submodule.mem_inf,
    hI.monomial_mem_sup_iff hJ, hI.monomial_mem_sup_iff hK, or_and_left]

private lemma IsMonomialIdeal.sup_finsetInf {ι : Type*} {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) {s : Finset ι} (hs : s.Nonempty)
    (f : ι → Ideal (MvPolynomial σ R)) (hf : ∀ i ∈ s, IsMonomialIdeal (f i)) :
    I ⊔ s.inf f = s.inf (fun i ↦ I ⊔ f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons a s' _ _ ih =>
    have hs'_mon : ∀ i ∈ s', IsMonomialIdeal (f i) :=
      fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hinf_mon : IsMonomialIdeal (s'.inf f) :=
      Finset.inf_eq_iInf s' f ▸ isMonomialIdeal_iInf fun i ↦ isMonomialIdeal_iInf (hs'_mon i)
    rw [Finset.inf_cons, Finset.inf_cons,
      hI.sup_inf_left (hf a (Finset.mem_cons_self a s')) hinf_mon, ih hs'_mon]

variable (R) in
/-- For any finite set `G : Finset (σ →₀ ℕ)` with `0 ∉ G`, the monomial ideal spanned by
`{monomial α 1 | α ∈ G}` is a finite `Finset.inf` of pure variable-power ideals. -/
theorem exists_finset_inf_purePowerIdeal_of_finset {G : Finset (σ →₀ ℕ)}
    (h0 : (0 : σ →₀ ℕ) ∉ G) :
    ∃ s : Finset (σ →₀ ℕ),
      Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' (G : Set (σ →₀ ℕ))) =
        s.inf (purePowerIdeal R) := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨{0}, by simp⟩
  | insert α G' _ ih =>
    have hα0 : α ≠ 0 := fun h ↦ h0 (h ▸ Finset.mem_insert_self α G')
    obtain ⟨s', hs'⟩ := ih fun h ↦ h0 (Finset.mem_insert_of_mem h)
    by_cases hs'_empty : s' = ∅
    · subst hs'_empty; rw [Finset.inf_empty] at hs'
      refine ⟨∅, ?_⟩
      rw [Finset.inf_empty, eq_top_iff, ← hs']
      exact Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert α G')))
    · have hs'_ne : s'.Nonempty := Finset.ne_empty_iff_nonempty.mp hs'_empty
      have hsup_ne : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα0
      refine ⟨α.support.biUnion
        (fun i ↦ s'.image (fun b ↦ minNonzeroFinsupp (Finsupp.single i (α i)) b)), ?_⟩
      rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, Ideal.span_union,
        monomial_one_eq_finset_inf_purePowerIdeal α, hs', Finset.inf_biUnion]
      have hmon_s' : IsMonomialIdeal (s'.inf (purePowerIdeal R)) := by
        rw [Finset.inf_eq_iInf]
        exact isMonomialIdeal_iInf fun b ↦ isMonomialIdeal_iInf fun _ ↦
          isMonomialIdeal_purePowerIdeal R b
      rw [sup_comm, hmon_s'.sup_finsetInf hsup_ne _ (fun _ _ ↦ isMonomialIdeal_purePowerIdeal R _)]
      refine Finset.inf_congr rfl fun i _ ↦ ?_
      rw [Finset.inf_image, sup_comm, (isMonomialIdeal_purePowerIdeal R _).sup_finsetInf hs'_ne _
        (fun b _ ↦ isMonomialIdeal_purePowerIdeal R b)]
      exact Finset.inf_congr rfl fun b _ ↦ purePowerIdeal_sup _ b

/-- **Finite irreducible monomial decomposition.** Over any commutative semiring `R` and finite
variable set `σ`, every proper monomial ideal `I ≠ ⊤` is a nonempty finite intersection of pure
variable-power ideals (note `I ≠ ⊤` automatically implies `Nontrivial R`). -/
theorem IsMonomialIdeal.exists_finset_inf_purePowerIdeal [Finite σ]
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤) :
    ∃ s : Finset (σ →₀ ℕ), s.Nonempty ∧ I = s.inf (purePowerIdeal R) := by
  have h0 : (0 : σ →₀ ℕ) ∉ minimalMonomialFinset I := fun h0mem ↦
    hne (Ideal.eq_top_of_isUnit_mem I
      (one_def (R := R) (σ := σ) ▸ (mem_minimalMonomialFinset_iff.mp h0mem).prop) isUnit_one)
  obtain ⟨s, hs⟩ := exists_finset_inf_purePowerIdeal_of_finset R h0
  rw [← hI.eq_span_minimalMonomialFinset] at hs
  exact ⟨s, Finset.ne_empty_iff_nonempty.mp fun hsemp ↦ hne (by simpa [hsemp] using hs), hs⟩

private lemma coeff_filter_sum [DecidableEq σ]
    (f : MvPolynomial σ R) (S : Finset σ) (u m : σ →₀ ℕ) :
    (∑ d ∈ f.support with d.filter (· ∈ S) = u, monomial d (f.coeff d)).coeff m =
      if m.filter (· ∈ S) = u then f.coeff m else 0 := by
  rw [coeff_sum]; split_ifs with hmu
  · by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d _ hdm; rw [coeff_monomial, ite_eq_right hdm.symm]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hm, hmu⟩))
    · rw [notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [coeff_monomial]
      exact ite_eq_right fun heq : m = d ↦ hm (heq.symm ▸ (Finset.mem_filter.mp hd).1)
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [coeff_monomial]
    exact ite_eq_right fun heq : m = d ↦ hmu (heq.symm ▸ (Finset.mem_filter.mp hd).2)
end Semiring

section Reduced
variable (R : Type*) [CommRing R] [IsReduced R]

/-- Over `[CommRing R] [IsReduced R]`, `(purePowerIdeal R a).radical = coordVarIdeal R a.support`.
-/
@[simp, grind =] theorem radical_purePowerIdeal (a : σ →₀ ℕ) :
    (purePowerIdeal R a).radical = coordVarIdeal R (a.support : Set σ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  rw [(isMonomialIdeal_purePowerIdeal R a).radical_eq_span_exponentRadical]
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨β, hβ, rfl⟩
    obtain ⟨i, hi, hai⟩ := mem_monomialUpperSet_purePowerIdeal_iff.mp hβ
    have hpos : 1 ≤ β i := (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)).trans hai
    have hexp : Finsupp.single i 1 ≤ exponentRadical β :=
      Finsupp.single_le_iff.mpr ((exponentRadical_apply β i).symm ▸ le_min hpos le_rfl)
    exact monomial_one_mem_of_le hexp
      (by rw [← X, coordVarIdeal_def]; exact Ideal.subset_span ⟨i, hi, rfl⟩)
  · rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩
    have hai_pos : 1 ≤ a i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have hmem : Finsupp.single i (a i) ∈ monomialUpperSet (purePowerIdeal R a) :=
      mem_monomialUpperSet_purePowerIdeal_iff.mpr ⟨i, hi, by rw [Finsupp.single_eq_same]⟩
    have hrad_eq : exponentRadical (Finsupp.single i (a i)) = Finsupp.single i 1 := by
      ext j; rw [exponentRadical_apply]
      by_cases hji : j = i
      · subst hji; rw [Finsupp.single_eq_same, Finsupp.single_eq_same, min_eq_right hai_pos]
      · rw [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hji]; exact Nat.zero_min 1
    exact (show (X i : MvPolynomial σ R) =
        monomial (exponentRadical (Finsupp.single i (a i))) 1 by rw [hrad_eq, X]) ▸
      Ideal.subset_span ⟨Finsupp.single i (a i), hmem, rfl⟩
end Reduced

section Domain
variable (R : Type*) [CommRing R] [IsDomain R]
private lemma purePowerIdeal_mul_mem_contradiction (a : σ →₀ ℕ) {f g : MvPolynomial σ R}
    (hfg : f * g ∈ purePowerIdeal R a) (hf : f ∉ purePowerIdeal R a)
    (hg : g ∉ coordVarIdeal R (a.support : Set σ)) : False := by
  classical
  set S : Finset σ := a.support
  set B : Finset (σ →₀ ℕ) := {m ∈ f.support | ∀ i ∈ S, m i < a i}
  have hB_nonempty : B.Nonempty := by
    rw [mem_purePowerIdeal_iff] at hf; push Not at hf
    obtain ⟨m, hm, hlt⟩ := hf; exact ⟨m, Finset.mem_filter.mpr ⟨hm, hlt⟩⟩
  let sDeg : (σ →₀ ℕ) → ℕ := fun m ↦ ∑ i ∈ S, m i
  obtain ⟨m₀, hm₀B, hm₀_min⟩ := B.exists_min_image sDeg hB_nonempty
  set u₀ : σ →₀ ℕ := m₀.filter (· ∈ S)
  have hu₀_lt (i : σ) (hi : i ∈ S) : u₀ i < a i :=
    Finsupp.filter_apply_pos (· ∈ S) m₀ hi ▸ (Finset.mem_filter.mp hm₀B).2 i hi
  let f₀_slice := ∑ m ∈ f.support with m.filter (· ∈ S) = u₀, monomial m (f.coeff m)
  let g₀_slice := ∑ m ∈ g.support with m.filter (· ∈ S) = 0, monomial m (g.coeff m)
  have hf₀_ne : f₀_slice ≠ 0 := fun h0 ↦ by
    have hc : f₀_slice.coeff m₀ = 0 := congrArg (fun p : MvPolynomial σ R ↦ p.coeff m₀) h0
    rw [coeff_filter_sum, ite_eq_left rfl] at hc
    exact mem_support_iff.mp (Finset.mem_filter.mp hm₀B).1 hc
  have hg₀_ne : g₀_slice ≠ 0 := by
    rw [mem_coordVarIdeal_iff] at hg; push Not at hg; obtain ⟨n₀, hn₀, hn₀_zero⟩ := hg
    have hn₀_filt : n₀.filter (· ∈ S) = 0 := Finsupp.ext fun i ↦ by
      by_cases hi : i ∈ S
      · rw [Finsupp.filter_apply_pos _ _ hi, zero_apply]; exact hn₀_zero i hi
      · rw [Finsupp.filter_apply_neg _ _ hi, zero_apply]
    intro h0
    have hc : g₀_slice.coeff n₀ = 0 := congrArg (fun p : MvPolynomial σ R ↦ p.coeff n₀) h0
    rw [coeff_filter_sum, ite_eq_left hn₀_filt] at hc
    exact mem_support_iff.mp hn₀ hc
  obtain ⟨c, hc_supp⟩ :=
    Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp (mul_ne_zero hf₀_ne hg₀_ne))
  have hc_filt : c.filter (· ∈ S) = u₀ := by
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul f₀_slice g₀_slice hc_supp)
    have hm₁_f : m₁.filter (· ∈ S) = u₀ := by
      by_contra hne; have hc1 := mem_support_iff.mp hm₁
      rw [coeff_filter_sum, ite_eq_right hne] at hc1; exact hc1 rfl
    have hm₂_f : m₂.filter (· ∈ S) = 0 := by
      by_contra hne; have hc2 := mem_support_iff.mp hm₂
      rw [coeff_filter_sum, ite_eq_right hne] at hc2; exact hc2 rfl
    ext i
    by_cases hi : i ∈ S
    · have h1 := congrArg (· i) hm₁_f; have h2 := congrArg (· i) hm₂_f
      simp only [Finsupp.filter_apply_pos _ _ hi, add_apply, zero_apply] at h1 h2 ⊢
      omega
    · simp [Finsupp.filter_apply_neg _ _ hi, u₀]
  have hcoeff_eq : (f * g).coeff c = (f₀_slice * g₀_slice).coeff c := by
    rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_eq : pq.1 + pq.2 = c := Finset.mem_antidiagonal.mp hpq
    by_cases hp0 : f.coeff pq.1 = 0
    · change f.coeff pq.1 * g.coeff pq.2 = f₀_slice.coeff pq.1 * g₀_slice.coeff pq.2
      rw [coeff_filter_sum, hp0, zero_mul]; split_ifs <;> exact (zero_mul _).symm
    by_cases hq0 : g.coeff pq.2 = 0
    · change f.coeff pq.1 * g.coeff pq.2 = f₀_slice.coeff pq.1 * g₀_slice.coeff pq.2
      rw [coeff_filter_sum (f := g), hq0, mul_zero]; split_ifs <;> exact (mul_zero _).symm
    have hp_supp : pq.1 ∈ f.support := mem_support_iff.mpr hp0
    have hp_B : pq.1 ∈ B := Finset.mem_filter.mpr ⟨hp_supp, fun i hi ↦ by
      have hle : pq.1 i ≤ c i := by
        have := congrArg (· i) hpq_eq; simp only [add_apply] at this; omega
      have hci : c i = u₀ i := by
        have := congrArg (· i) hc_filt; rwa [Finsupp.filter_apply_pos _ _ hi] at this
      exact lt_of_le_of_lt hle (hci ▸ hu₀_lt i hi)⟩
    have hdeg_min : sDeg m₀ ≤ sDeg pq.1 := hm₀_min pq.1 hp_B
    have hdeg_sum : sDeg pq.1 + sDeg pq.2 = sDeg m₀ :=
      (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun i _ ↦ congrArg (· i) hpq_eq))
        |>.trans ((Finset.sum_congr rfl fun i hi ↦ by
            have := congrArg (· i) hc_filt; rwa [Finsupp.filter_apply_pos _ _ hi] at this).trans
          (Finset.sum_congr rfl fun i hi ↦ Finsupp.filter_apply_pos _ _ hi))
    have hzero : ∀ i ∈ S, pq.2 i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp (by omega : sDeg pq.2 = 0)
    have hpq2_filt : pq.2.filter (· ∈ S) = 0 := Finsupp.ext fun i ↦ by
      by_cases hi : i ∈ S
      · rw [Finsupp.filter_apply_pos _ _ hi, zero_apply]; exact hzero i hi
      · rw [Finsupp.filter_apply_neg _ _ hi, zero_apply]
    have hpq1_filt : pq.1.filter (· ∈ S) = u₀ := Finsupp.ext fun i ↦ by
      by_cases hi : i ∈ S
      · have hsum := congrArg (· i) hpq_eq; have hc_i := congrArg (· i) hc_filt
        have hz := hzero i hi
        simp only [add_apply, Finsupp.filter_apply_pos _ _ hi] at hsum hc_i ⊢; omega
      · simp [Finsupp.filter_apply_neg _ _ hi, u₀]
    change f.coeff pq.1 * g.coeff pq.2 = f₀_slice.coeff pq.1 * g₀_slice.coeff pq.2
    rw [coeff_filter_sum, coeff_filter_sum, ite_eq_left hpq1_filt, ite_eq_left hpq2_filt]
  obtain ⟨i, hiS, hai⟩ := mem_purePowerIdeal_iff.mp hfg c
    (mem_support_iff.mpr (hcoeff_eq ▸ mem_support_iff.mp hc_supp))
  have hci : c i = u₀ i := by
    have := congrArg (· i) hc_filt; rwa [Finsupp.filter_apply_pos _ _ hiS] at this
  exact absurd hai (not_le_of_gt (hci ▸ hu₀_lt i hiS))

/-- **Primarity of pure variable-power ideals over integral domains.** Over `[CommRing R]`
`[IsDomain R]`, `purePowerIdeal R a` is `(coordVarIdeal R a.support)`-primary. -/
theorem isPPrimary_purePowerIdeal (a : σ →₀ ℕ) :
    (purePowerIdeal R a).IsPPrimary (coordVarIdeal R (a.support : Set σ)) := by
  have hrad := radical_purePowerIdeal R a
  refine ⟨Ideal.isPrimary_iff.mpr ⟨purePowerIdeal_ne_top R a, fun {f g} hfg ↦ ?_⟩, hrad⟩
  rw [hrad, or_iff_not_imp_left]; intro hf; by_contra hg
  exact purePowerIdeal_mul_mem_contradiction R a hfg hf hg

/-- Over `[CommRing R] [IsDomain R]`, `purePowerIdeal R a` is primary. -/
theorem isPrimary_purePowerIdeal (a : σ →₀ ℕ) : (purePowerIdeal R a).IsPrimary :=
  (isPPrimary_purePowerIdeal R a).isPrimary

variable {R} in
/-- Over `[CommRing R] [IsDomain R] [Finite σ]`, every proper monomial ideal `I ≠ ⊤` admits a
nonempty finite primary decomposition into pure variable-power primary ideals. -/
theorem IsMonomialIdeal.exists_finset_inf_purePowerIdeal_isPrimary [Finite σ]
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤) :
    ∃ s : Finset (σ →₀ ℕ), s.Nonempty ∧ I = s.inf (purePowerIdeal R) ∧
      ∀ a ∈ s, (purePowerIdeal R a).IsPrimary := by
  obtain ⟨s, hne_s, hs⟩ := hI.exists_finset_inf_purePowerIdeal hne
  exact ⟨s, hne_s, hs, fun a _ ↦ isPrimary_purePowerIdeal R a⟩
end Domain
end PurePowerIdeals

/-! ### 5. Concrete decomposition witnesses in `MvPolynomial (Fin 2) ℤ` -/

section Witnesses

/-- Proper monomial ideal `(X 0 ^ 2, X 0 * X 1, X 1 ^ 3)` in `MvPolynomial (Fin 2) ℤ`. -/
noncomputable def monomialWitnessIdeal : Ideal (MvPolynomial (Fin 2) ℤ) :=
  Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 3}

/-- Definitional unfolding of `MvPolynomial.monomialWitnessIdeal`. -/
lemma monomialWitnessIdeal_def :
    monomialWitnessIdeal =
      Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1, X 1 ^ 3} : Set (MvPolynomial (Fin 2) ℤ)) := rfl

/-- First pure variable-power component `(X 0 ^ 2, X 1)` of `monomialWitnessIdeal`. -/
noncomputable def monomialWitnessPure₁ : Ideal (MvPolynomial (Fin 2) ℤ) :=
  purePowerIdeal ℤ (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1)

/-- Definitional unfolding of `MvPolynomial.monomialWitnessPure₁`. -/
lemma monomialWitnessPure₁_def :
    monomialWitnessPure₁ =
      purePowerIdeal ℤ (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1) := rfl

/-- Second pure variable-power component `(X 0, X 1 ^ 3)` of `monomialWitnessIdeal`. -/
noncomputable def monomialWitnessPure₂ : Ideal (MvPolynomial (Fin 2) ℤ) :=
  purePowerIdeal ℤ (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 3)

/-- Definitional unfolding of `MvPolynomial.monomialWitnessPure₂`. -/
lemma monomialWitnessPure₂_def :
    monomialWitnessPure₂ =
      purePowerIdeal ℤ (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 3) := rfl

private lemma monomialWitnessIdeal_eq_span_monomial :
    monomialWitnessIdeal =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℤ)) ''
        {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 3}) := by
  rw [monomialWitnessIdeal_def]; congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  have hmul : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  rw [X_pow_eq_monomial, X_pow_eq_monomial, hmul]
  exact ⟨fun h ↦ h.elim (fun hp ↦ hp ▸ ⟨_, Or.inl rfl, rfl⟩) fun h2 ↦
    h2.elim (fun hp ↦ hp ▸ ⟨_, Or.inr (Or.inl rfl), rfl⟩)
      (fun hp ↦ hp ▸ ⟨_, Or.inr (Or.inr rfl), rfl⟩),
    by rintro ⟨_, (rfl | rfl | rfl), rfl⟩ <;> simp⟩

/-- `monomialWitnessIdeal` is a monomial ideal in `MvPolynomial (Fin 2) ℤ`. -/
theorem isMonomialIdeal_monomialWitnessIdeal : IsMonomialIdeal monomialWitnessIdeal :=
  monomialWitnessIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _

private lemma mem_monomialUpperSet_monomialWitnessIdeal_iff {m : Fin 2 →₀ ℕ} :
    m ∈ monomialUpperSet monomialWitnessIdeal ↔
      2 ≤ m 0 ∨ (1 ≤ m 0 ∧ 1 ≤ m 1) ∨ 3 ≤ m 1 := by
  rw [mem_monomialUpperSet_iff, monomialWitnessIdeal_eq_span_monomial,
    monomial_one_mem_span_monomial_image_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Finsupp.single_le_iff]
  exact or_congr_right (or_congr_left ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
    fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> simpa⟩)

private lemma mem_monomialUpperSet_monomialWitnessPure₁_iff {m : Fin 2 →₀ ℕ} :
    m ∈ monomialUpperSet monomialWitnessPure₁ ↔ 2 ≤ m 0 ∨ 1 ≤ m 1 := by
  rw [monomialWitnessPure₁_def, mem_monomialUpperSet_purePowerIdeal_iff]
  exact ⟨by rintro ⟨i, _, hle⟩; fin_cases i
            · exact Or.inl (by simpa using hle)
            · exact Or.inr (by simpa using hle),
    fun h ↦ h.elim (fun h0 ↦ ⟨0, by simp, by simpa using h0⟩)
      (fun h1 ↦ ⟨1, by simp, by simpa using h1⟩)⟩

private lemma mem_monomialUpperSet_monomialWitnessPure₂_iff {m : Fin 2 →₀ ℕ} :
    m ∈ monomialUpperSet monomialWitnessPure₂ ↔ 1 ≤ m 0 ∨ 3 ≤ m 1 := by
  rw [monomialWitnessPure₂_def, mem_monomialUpperSet_purePowerIdeal_iff]
  exact ⟨by rintro ⟨i, _, hle⟩; fin_cases i
            · exact Or.inl (by simpa using hle)
            · exact Or.inr (by simpa using hle),
    fun h ↦ h.elim (fun h0 ↦ ⟨0, by simp, by simpa using h0⟩)
      (fun h1 ↦ ⟨1, by simp, by simpa using h1⟩)⟩

/-- `monomialWitnessIdeal` is a proper ideal of `MvPolynomial (Fin 2) ℤ`. -/
theorem monomialWitnessIdeal_ne_top : monomialWitnessIdeal ≠ ⊤ := fun htop ↦ by
  have h0 : (0 : Fin 2 →₀ ℕ) ∈ monomialUpperSet monomialWitnessIdeal :=
    mem_monomialUpperSet_iff.mpr (htop ▸ Submodule.mem_top)
  rw [mem_monomialUpperSet_monomialWitnessIdeal_iff] at h0; simp at h0

/-- Irreducible primary decomposition `monomialWitnessIdeal =
monomialWitnessPure₁ ⊓ monomialWitnessPure₂` in `MvPolynomial (Fin 2) ℤ`. -/
theorem monomialWitnessIdeal_eq_inf :
    monomialWitnessIdeal = monomialWitnessPure₁ ⊓ monomialWitnessPure₂ := by
  have hmon₁ : IsMonomialIdeal monomialWitnessPure₁ := isMonomialIdeal_purePowerIdeal ℤ _
  have hmon₂ : IsMonomialIdeal monomialWitnessPure₂ := isMonomialIdeal_purePowerIdeal ℤ _
  refine (isMonomialIdeal_monomialWitnessIdeal.ext_iff (hmon₁.inf hmon₂)).mpr fun m ↦ ?_
  rw [← mem_monomialUpperSet_iff, ← mem_monomialUpperSet_iff, monomialUpperSet_inf,
    UpperSet.mem_sup_iff, mem_monomialUpperSet_monomialWitnessIdeal_iff,
    mem_monomialUpperSet_monomialWitnessPure₁_iff, mem_monomialUpperSet_monomialWitnessPure₂_iff]
  omega

/-- First incomparability witness: `¬ monomialWitnessPure₁ ≤ monomialWitnessPure₂`. -/
theorem monomialWitnessPure₁_not_le_monomialWitnessPure₂ :
    ¬ monomialWitnessPure₁ ≤ monomialWitnessPure₂ := fun hle ↦ by
  have hm₂ : Finsupp.single (1 : Fin 2) 1 ∈ monomialUpperSet monomialWitnessPure₂ :=
    hle (mem_monomialUpperSet_monomialWitnessPure₁_iff.mpr (Or.inr (by simp)))
  rw [mem_monomialUpperSet_monomialWitnessPure₂_iff] at hm₂; simp at hm₂

/-- Second incomparability witness: `¬ monomialWitnessPure₂ ≤ monomialWitnessPure₁`. -/
theorem monomialWitnessPure₂_not_le_monomialWitnessPure₁ :
    ¬ monomialWitnessPure₂ ≤ monomialWitnessPure₁ := fun hle ↦ by
  have hm₁ : Finsupp.single (0 : Fin 2) 1 ∈ monomialUpperSet monomialWitnessPure₁ :=
    hle (mem_monomialUpperSet_monomialWitnessPure₂_iff.mpr (Or.inl (by simp)))
  rw [mem_monomialUpperSet_monomialWitnessPure₁_iff] at hm₁; simp at hm₁

/-- `monomialWitnessIdeal` is not equal to any single `purePowerIdeal ℤ a`. -/
theorem not_exists_eq_purePowerIdeal_monomialWitnessIdeal :
    ¬ ∃ a : Fin 2 →₀ ℕ, monomialWitnessIdeal = purePowerIdeal ℤ a := by
  rintro ⟨a, ha⟩
  have hmon₁ : IsMonomialIdeal monomialWitnessPure₁ := isMonomialIdeal_purePowerIdeal ℤ _
  have hmon₂ : IsMonomialIdeal monomialWitnessPure₂ := isMonomialIdeal_purePowerIdeal ℤ _
  have heq : purePowerIdeal ℤ a = monomialWitnessPure₁ ⊓ monomialWitnessPure₂ :=
    ha.symm.trans monomialWitnessIdeal_eq_inf
  rcases IsMonomialIdeal.eq_or_eq_of_purePowerIdeal_eq_inf hmon₁ hmon₂ heq with h1 | h2
  · exact monomialWitnessPure₁_not_le_monomialWitnessPure₂ (h1 ▸ heq.trans_le inf_le_right)
  · exact monomialWitnessPure₂_not_le_monomialWitnessPure₁ (h2 ▸ heq.trans_le inf_le_left)

/-- `monomialWitnessIdeal.radical = coordVarIdeal ℤ Set.univ = (X 0, X 1)`. -/
theorem radical_monomialWitnessIdeal :
    monomialWitnessIdeal.radical = coordVarIdeal ℤ (Set.univ : Set (Fin 2)) := by
  have hsupp₁ : (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1).support =
      Finset.univ := by ext i; fin_cases i <;> simp
  have hsupp₂ : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 3).support =
      Finset.univ := by ext i; fin_cases i <;> simp
  rw [monomialWitnessIdeal_eq_inf, Ideal.radical_inf, monomialWitnessPure₁_def,
    monomialWitnessPure₂_def, radical_purePowerIdeal, radical_purePowerIdeal, hsupp₁, hsupp₂,
    Finset.coe_univ, inf_idem]

/-- Non-vacuity and separation witness: in `MvPolynomial (Fin 2) ℤ`, there exists a proper nonzero
monomial ideal not equal to any single `purePowerIdeal ℤ a`. -/
theorem exists_proper_isMonomialIdeal_not_eq_purePowerIdeal :
    ∃ I : Ideal (MvPolynomial (Fin 2) ℤ),
      IsMonomialIdeal I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧ ¬ ∃ a : Fin 2 →₀ ℕ, I = purePowerIdeal ℤ a := by
  refine ⟨monomialWitnessIdeal, isMonomialIdeal_monomialWitnessIdeal, fun hbot ↦ ?_,
    monomialWitnessIdeal_ne_top, not_exists_eq_purePowerIdeal_monomialWitnessIdeal⟩
  have hm : Finsupp.single (0 : Fin 2) 2 ∈ monomialUpperSet monomialWitnessIdeal :=
    mem_monomialUpperSet_monomialWitnessIdeal_iff.mpr (Or.inl (by simp))
  rw [hbot, monomialUpperSet_bot] at hm
  exact UpperSet.notMem_top hm
end Witnesses
end MvPolynomial
end
