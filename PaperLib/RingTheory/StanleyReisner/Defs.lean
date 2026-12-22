module

public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner

import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Monomial Ideals, Galois Bijection, Alexander Duality, and Standard Monomial Basis

Ring-theoretic and order-theoretic foundations of Stanley–Reisner theory over arbitrary vertex
types `ι` and commutative semirings or rings `R`, extending
`PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner`.

## Main declarations

- `LowerSet.toSetLowerSet`, `LowerSet.ofSetLowerSet`, `LowerSet.IsFacet`, `LowerSet.facets`,
  `LowerSet.isFacet_compl_iff_isMinimalNonFace_alexanderDual`: finite-subset/subset lower-set
  bridge, facets, and facet–minimal-non-face Alexander duality.
- `MvPolynomial.IsMonomialIdeal`, `MvPolynomial.IsSquarefreeMonomialIdeal`,
  `MvPolynomial.IsMonomialIdeal.isHomogeneous`, `MvPolynomial.IsSquarefreeMonomialIdeal.isRadical`:
  monomial and squarefree monomial ideals, homogeneity, and radicality over `[IsReduced R]`.
- `MvPolynomial.stanleyReisnerComplex`, `MvPolynomial.stanleyReisnerOrderIso`,
  `MvPolynomial.coordVarIdeal`: Stanley–Reisner complex, Galois anti-isomorphism, and Alexander
  duality between minimal non-faces and facet prime ideals.
- `MvPolynomial.faceSupportedSubmodule`, `MvPolynomial.faceTruncate`,
  `MvPolynomial.stanleyReisnerLinearEquiv`, `MvPolynomial.stanleyReisnerMonomialBasis`:
  idempotent truncation, linear face-ring decomposition, and standard monomial `R`-basis.
- `MvPolynomial.exists_isMonomialIdeal`, `MvPolynomial.exists_not_isMonomialIdeal`,
  `MvPolynomial.exists_isSquarefreeMonomialIdeal`,
  `MvPolynomial.exists_not_isSquarefreeMonomialIdeal`: `[Nontrivial R]` `Fin 2` witnesses.
-/
public section

namespace LowerSet
section SetFinsetBridge
variable {ι : Type*}
/-- Embeds `Δ : LowerSet (Finset ι)` into `LowerSet (Set ι)` via finite-subset membership. -/
def toSetLowerSet (Δ : LowerSet (Finset ι)) : LowerSet (Set ι) :=
  ⟨{S : Set ι | ∀ ⦃σ : Finset ι⦄, (σ : Set ι) ⊆ S → σ ∈ Δ},
    fun _ _ hTS hS _ hσT ↦ hS (hσT.trans hTS)⟩

/-- Definitional formula for `LowerSet.toSetLowerSet`. -/
lemma toSetLowerSet_def (Δ : LowerSet (Finset ι)) :
    Δ.toSetLowerSet = ⟨{S : Set ι | ∀ ⦃σ : Finset ι⦄, (σ : Set ι) ⊆ S → σ ∈ Δ},
      fun _ _ hTS hS _ hσT ↦ hS (hσT.trans hTS)⟩ := (rfl)

/-- Underlying carrier set of `Δ.toSetLowerSet`. -/
@[simp] lemma coe_toSetLowerSet (Δ : LowerSet (Finset ι)) :
    (Δ.toSetLowerSet : Set (Set ι)) = {S : Set ι | ∀ ⦃σ : Finset ι⦄, (σ : Set ι) ⊆ S → σ ∈ Δ} :=
  (rfl)

/-- Membership criterion for `Δ.toSetLowerSet`: every finite subset of `S` belongs to `Δ`. -/
@[grind =] lemma mem_toSetLowerSet {Δ : LowerSet (Finset ι)} {S : Set ι} :
    S ∈ Δ.toSetLowerSet ↔ ∀ ⦃σ : Finset ι⦄, (σ : Set ι) ⊆ S → σ ∈ Δ := Iff.rfl

/-- A finite subset `(σ : Set ι)` belongs to `Δ.toSetLowerSet` iff `σ ∈ Δ`. -/
@[simp, grind =] lemma mem_toSetLowerSet_coe {Δ : LowerSet (Finset ι)} {σ : Finset ι} :
    (σ : Set ι) ∈ Δ.toSetLowerSet ↔ σ ∈ Δ :=
  ⟨fun h ↦ h Set.Subset.rfl, fun h _ hτ ↦ Δ.lower (Finset.coe_subset.mp hτ) h⟩

/-- Restricts `F : LowerSet (Set ι)` to finite subsets `{σ : Finset ι | (σ : Set ι) ∈ F}`. -/
def ofSetLowerSet (F : LowerSet (Set ι)) : LowerSet (Finset ι) :=
  ⟨{σ : Finset ι | (σ : Set ι) ∈ F}, fun _ _ hτσ hσ ↦ F.lower (Finset.coe_subset.mpr hτσ) hσ⟩

/-- Definitional formula for `LowerSet.ofSetLowerSet`. -/
lemma ofSetLowerSet_def (F : LowerSet (Set ι)) :
    F.ofSetLowerSet = ⟨{σ : Finset ι | (σ : Set ι) ∈ F},
      fun _ _ hτσ hσ ↦ F.lower (Finset.coe_subset.mpr hτσ) hσ⟩ := (rfl)

/-- Underlying carrier set of `F.ofSetLowerSet`. -/
@[simp] lemma coe_ofSetLowerSet (F : LowerSet (Set ι)) :
    (F.ofSetLowerSet : Set (Finset ι)) = {σ : Finset ι | (σ : Set ι) ∈ F} := (rfl)

/-- Membership criterion for `F.ofSetLowerSet`: `σ ∈ F.ofSetLowerSet ↔ (σ : Set ι) ∈ F`. -/
@[simp, grind =] lemma mem_ofSetLowerSet {F : LowerSet (Set ι)} {σ : Finset ι} :
    σ ∈ F.ofSetLowerSet ↔ (σ : Set ι) ∈ F := Iff.rfl

/-- Retracting `Δ.toSetLowerSet` to finite subsets recovers `Δ`. -/
@[simp, grind =] theorem ofSetLowerSet_toSetLowerSet (Δ : LowerSet (Finset ι)) :
    Δ.toSetLowerSet.ofSetLowerSet = Δ := SetLike.ext fun _ ↦ mem_toSetLowerSet_coe

/-- Every subset lower set `F` is contained in `F.ofSetLowerSet.toSetLowerSet`. -/
theorem le_toSetLowerSet (F : LowerSet (Set ι)) : F ≤ F.ofSetLowerSet.toSetLowerSet :=
  fun _ hS _ hσS ↦ F.lower hσS hS

/-- Over `[Finite ι]`, `F.ofSetLowerSet.toSetLowerSet = F` for every `F : LowerSet (Set ι)`. -/
@[simp] theorem toSetLowerSet_ofSetLowerSet [Finite ι] (F : LowerSet (Set ι)) :
    F.ofSetLowerSet.toSetLowerSet = F :=
  le_antisymm (fun S hS ↦ by
    have hfin := Set.toFinite S; simpa [hfin.coe_toFinset] using hS hfin.coe_toFinset.subset)
    F.le_toSetLowerSet

/-- Embedding `⊥ : LowerSet (Finset ι)` into `LowerSet (Set ι)` yields `⊥`. -/
@[simp, grind =] theorem toSetLowerSet_bot : (⊥ : LowerSet (Finset ι)).toSetLowerSet = ⊥ :=
  SetLike.ext fun _ ↦
    ⟨fun h ↦ mem_toSetLowerSet.mp h (by simp : ((∅ : Finset ι) : Set ι) ⊆ _), False.elim⟩

/-- Embedding `⊤ : LowerSet (Finset ι)` into `LowerSet (Set ι)` yields `⊤`. -/
@[simp, grind =] theorem toSetLowerSet_top : (⊤ : LowerSet (Finset ι)).toSetLowerSet = ⊤ :=
  SetLike.ext fun _ ↦ by simp [mem_toSetLowerSet]

/-- `LowerSet.toSetLowerSet` preserves binary infima. -/
@[simp, grind =] theorem toSetLowerSet_inf (Δ₁ Δ₂ : LowerSet (Finset ι)) :
    (Δ₁ ⊓ Δ₂).toSetLowerSet = Δ₁.toSetLowerSet ⊓ Δ₂.toSetLowerSet :=
  SetLike.ext fun _ ↦ by
    simp only [mem_inf_iff, mem_toSetLowerSet]
    exact ⟨fun h ↦ ⟨fun _ hσ ↦ (h hσ).1, fun _ hσ ↦ (h hσ).2⟩,
      fun ⟨h₁, h₂⟩ _ hσ ↦ ⟨h₁ hσ, h₂ hσ⟩⟩

/-- `LowerSet.toSetLowerSet` is monotone. -/
theorem toSetLowerSet_mono : Monotone (toSetLowerSet : LowerSet (Finset ι) → LowerSet (Set ι)) :=
  fun _ _ h _ hS _ hσ ↦ h (hS hσ)

/-- `LowerSet.ofSetLowerSet` is monotone. -/
theorem ofSetLowerSet_mono : Monotone (ofSetLowerSet : LowerSet (Set ι) → LowerSet (Finset ι)) :=
  fun _ _ h _ hσ ↦ h hσ

/-- `LowerSet.toSetLowerSet` reflects and preserves order. -/
@[simp, grind =] theorem toSetLowerSet_le_toSetLowerSet_iff {Δ₁ Δ₂ : LowerSet (Finset ι)} :
    Δ₁.toSetLowerSet ≤ Δ₂.toSetLowerSet ↔ Δ₁ ≤ Δ₂ :=
  ⟨fun h _ hσ ↦ mem_toSetLowerSet_coe.mp (h (mem_toSetLowerSet_coe.mpr hσ)),
    fun h ↦ toSetLowerSet_mono h⟩

/-- `LowerSet.toSetLowerSet` is injective. -/
@[simp, grind =] theorem toSetLowerSet_inj {Δ₁ Δ₂ : LowerSet (Finset ι)} :
    Δ₁.toSetLowerSet = Δ₂.toSetLowerSet ↔ Δ₁ = Δ₂ :=
  ⟨fun h ↦ le_antisymm (toSetLowerSet_le_toSetLowerSet_iff.mp h.le)
    (toSetLowerSet_le_toSetLowerSet_iff.mp h.ge), fun h ↦ h ▸ rfl⟩

/-- Restricting `⊥ : LowerSet (Set ι)` to finite subsets yields `⊥`. -/
@[simp, grind =] theorem ofSetLowerSet_bot : (⊥ : LowerSet (Set ι)).ofSetLowerSet = ⊥ :=
  SetLike.ext fun _ ↦ by simp

/-- Restricting `⊤ : LowerSet (Set ι)` to finite subsets yields `⊤`. -/
@[simp, grind =] theorem ofSetLowerSet_top : (⊤ : LowerSet (Set ι)).ofSetLowerSet = ⊤ :=
  SetLike.ext fun _ ↦ by simp

/-- `LowerSet.ofSetLowerSet` preserves binary suprema. -/
@[simp, grind =] theorem ofSetLowerSet_sup (F G : LowerSet (Set ι)) :
    (F ⊔ G).ofSetLowerSet = F.ofSetLowerSet ⊔ G.ofSetLowerSet := SetLike.ext fun _ ↦ by simp

/-- `LowerSet.ofSetLowerSet` preserves binary infima. -/
@[simp, grind =] theorem ofSetLowerSet_inf (F G : LowerSet (Set ι)) :
    (F ⊓ G).ofSetLowerSet = F.ofSetLowerSet ⊓ G.ofSetLowerSet := SetLike.ext fun _ ↦ by simp

/-- `S : Set ι` is a facet of `F : LowerSet (Set ι)` if it is inclusion-maximal in `F`. -/
def IsFacet (F : LowerSet (Set ι)) (S : Set ι) : Prop := Maximal (· ∈ F) S

/-- Definitional expansion of `LowerSet.IsFacet`. -/
lemma isFacet_def (F : LowerSet (Set ι)) (S : Set ι) : F.IsFacet S = Maximal (· ∈ F) S := (rfl)

/-- Characterization of `LowerSet.IsFacet`: `S ∈ F` and no strictly larger face lies in `F`. -/
@[simp, grind =] lemma isFacet_iff {F : LowerSet (Set ι)} {S : Set ι} :
    F.IsFacet S ↔ S ∈ F ∧ ∀ ⦃T : Set ι⦄, T ∈ F → S ⊆ T → T ⊆ S := Iff.rfl

/-- `S` is a facet of `F` iff `S ∈ F` and every `T ∈ F` containing `S` equals `S`. -/
lemma isFacet_iff_eq {F : LowerSet (Set ι)} {S : Set ι} :
    F.IsFacet S ↔ S ∈ F ∧ ∀ ⦃T : Set ι⦄, T ∈ F → S ⊆ T → T = S :=
  ⟨fun ⟨hS, hmax⟩ ↦ ⟨hS, fun _ hT hST ↦ Set.Subset.antisymm (hmax hT hST) hST⟩,
    fun ⟨hS, hmax⟩ ↦ ⟨hS, fun _ hT hST ↦ (hmax hT hST).subset⟩⟩

/-- The set of all facets (inclusion-maximal faces) of `F : LowerSet (Set ι)`. -/
def facets (F : LowerSet (Set ι)) : Set (Set ι) := {S : Set ι | F.IsFacet S}

/-- Definitional expansion of `LowerSet.facets`. -/
lemma facets_def (F : LowerSet (Set ι)) : F.facets = {S : Set ι | F.IsFacet S} := (rfl)

/-- Membership criterion for `LowerSet.facets`: `S ∈ F.facets ↔ F.IsFacet S`. -/
@[simp, grind =] lemma mem_facets_iff {F : LowerSet (Set ι)} {S : Set ι} :
    S ∈ F.facets ↔ F.IsFacet S := Iff.rfl

/-- `(S : Set ι)ᶜ` is a facet of `F` iff `S` is a minimal finite non-face of `F.alexanderDual`. -/
theorem isFacet_compl_iff_isMinimalNonFace_alexanderDual {F : LowerSet (Set ι)} {S : Finset ι} :
    F.IsFacet (S : Set ι)ᶜ ↔ F.alexanderDual.IsMinimalNonFace S := by
  rw [isFacet_iff_eq, isMinimalNonFace_iff, mem_alexanderDual_iff, not_not]
  refine and_congr_right fun _ ↦ ⟨fun hmax T hTS ↦ ?_, fun hmin U hUF hSU ↦ ?_⟩
  · rw [mem_alexanderDual_iff]; intro hTF
    have heq := hmax hTF (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hTS.subset))
    exact hTS.ne (Finset.coe_inj.mp (compl_injective heq.symm)).symm
  · by_contra hne
    have hUsub : Uᶜ ⊂ (S : Set ι) := Set.ssubset_iff_subset_ne.mpr
      ⟨Set.compl_subset_comm.mp hSU,
        fun hc ↦ hne ((_root_.compl_compl U).symm.trans (congrArg (·ᶜ) hc))⟩
    have hUfin : Uᶜ.Finite := S.finite_toSet.subset hUsub.subset
    have hmem := hmin (Finset.coe_ssubset.mp (hUfin.coe_toFinset.symm ▸ hUsub))
    rw [mem_alexanderDual_iff, hUfin.coe_toFinset, _root_.compl_compl] at hmem; exact hmem hUF

/-- `(S : Set ι)ᶜ` is a facet of `F.alexanderDual` iff `S` is a minimal finite non-face of `F`. -/
theorem isFacet_alexanderDual_compl_iff_isMinimalNonFace {F : LowerSet (Set ι)} {S : Finset ι} :
    F.alexanderDual.IsFacet (S : Set ι)ᶜ ↔ F.IsMinimalNonFace S := by
  rw [isFacet_compl_iff_isMinimalNonFace_alexanderDual, alexanderDual_alexanderDual]

/-- Over `[Finite ι]`, every member of `F : LowerSet (Set ι)` is contained in a facet of `F`. -/
theorem exists_subset_isFacet [Finite ι] {F : LowerSet (Set ι)} {S : Set ι} (hS : S ∈ F) :
    ∃ M, S ⊆ M ∧ F.IsFacet M := by
  have hnot : (Sᶜ.toFinite.toFinset : Set ι) ∉ F.alexanderDual := by
    rw [Set.Finite.coe_toFinset, mem_alexanderDual_iff, _root_.compl_compl, not_not]; exact hS
  obtain ⟨T, hTS, hTmin⟩ := exists_subset_isMinimalNonFace hnot
  refine ⟨(T : Set ι)ᶜ, Set.subset_compl_comm.mp ?_,
    isFacet_compl_iff_isMinimalNonFace_alexanderDual.mpr hTmin⟩
  simpa [Set.Finite.coe_toFinset] using Finset.coe_subset.mpr hTS
end SetFinsetBridge
end LowerSet

namespace MvPolynomial

section MonomialIdeals
variable {R : Type*} [CommSemiring R] {ι : Type*}
/-- `I` is a monomial ideal if `monomial m 1 ∈ I` for every `f ∈ I` and `m ∈ f.support`. -/
def IsMonomialIdeal (I : Ideal (MvPolynomial ι R)) : Prop :=
  ∀ ⦃f : MvPolynomial ι R⦄, f ∈ I → ∀ m ∈ f.support, monomial m (1 : R) ∈ I

/-- Definitional expansion of `MvPolynomial.IsMonomialIdeal`. -/
lemma isMonomialIdeal_def (I : Ideal (MvPolynomial ι R)) :
    IsMonomialIdeal I =
      (∀ ⦃f : MvPolynomial ι R⦄, f ∈ I → ∀ m ∈ f.support, monomial m (1 : R) ∈ I) := (rfl)

/-- Characterization of `MvPolynomial.IsMonomialIdeal` via support monomials. -/
@[grind =] lemma isMonomialIdeal_iff {I : Ideal (MvPolynomial ι R)} :
    IsMonomialIdeal I ↔
      ∀ ⦃f : MvPolynomial ι R⦄, f ∈ I → ∀ m ∈ f.support, monomial m (1 : R) ∈ I := Iff.rfl

private lemma monomial_eq_C_mul_monomial_one (m : ι →₀ ℕ) (r : R) :
    monomial m r = C r * monomial m (1 : R) := by rw [C_mul_monomial, mul_one]

/-- An ideal generated by any set of monic monomials is a monomial ideal. -/
theorem isMonomialIdeal_span_monomial_image (M : Set (ι →₀ ℕ)) :
    IsMonomialIdeal (Ideal.span ((fun m ↦ monomial m (1 : R)) '' M)) := by
  rw [isMonomialIdeal_iff]; intro f hf m hm
  obtain ⟨s, hs, hsm⟩ := mem_ideal_span_monomial_image.mp hf m hm
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hsm
  have hmul : monomial (s + d) (1 : R) = monomial d 1 * monomial s 1 := by
    rw [monomial_mul_monomial, mul_one, add_comm]
  exact hmul ▸ Ideal.mul_mem_left _ (monomial d 1) (Ideal.subset_span ⟨s, hs, rfl⟩)

/-- Every monomial ideal equals the ideal spanned by the monic monomials belonging to it. -/
theorem IsMonomialIdeal.eq_span_monomial {I : Ideal (MvPolynomial ι R)} (hI : IsMonomialIdeal I) :
    I = Ideal.span ((fun m ↦ monomial m (1 : R)) '' {m : ι →₀ ℕ | monomial m (1 : R) ∈ I}) := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr fun _ ⟨_, hm, hrfl⟩ ↦ hrfl ▸ hm)
  rw [f.as_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
  rw [monomial_eq_C_mul_monomial_one]
  exact Ideal.mul_mem_left _ (C (f.coeff m))
    (Ideal.subset_span ⟨m, isMonomialIdeal_iff.mp hI hf m hm, rfl⟩)

/-- `I` is a monomial ideal iff `I` is spanned by `(fun m ↦ monomial m 1) '' M` for some `M`. -/
theorem isMonomialIdeal_iff_exists_span {I : Ideal (MvPolynomial ι R)} :
    IsMonomialIdeal I ↔ ∃ M : Set (ι →₀ ℕ), I = Ideal.span ((fun m ↦ monomial m (1 : R)) '' M) :=
  ⟨fun hI ↦ ⟨{m | monomial m 1 ∈ I}, hI.eq_span_monomial⟩,
    fun ⟨M, hM⟩ ↦ hM ▸ isMonomialIdeal_span_monomial_image M⟩

/-- Membership criterion for a monomial ideal: `f ∈ I ↔ ∀ m ∈ f.support, monomial m 1 ∈ I`. -/
theorem IsMonomialIdeal.mem_iff {I : Ideal (MvPolynomial ι R)} (hI : IsMonomialIdeal I)
    {f : MvPolynomial ι R} : f ∈ I ↔ ∀ m ∈ f.support, monomial m (1 : R) ∈ I := by
  refine ⟨fun hf m hm ↦ isMonomialIdeal_iff.mp hI hf m hm, fun hf ↦ ?_⟩
  rw [f.as_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
  rw [monomial_eq_C_mul_monomial_one]; exact Ideal.mul_mem_left _ (C (f.coeff m)) (hf m hm)

/-- Two monomial ideals are equal iff they contain the same monic monomials. -/
theorem IsMonomialIdeal.ext_iff {I J : Ideal (MvPolynomial ι R)}
    (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    I = J ↔ ∀ m : ι →₀ ℕ, monomial m (1 : R) ∈ I ↔ monomial m (1 : R) ∈ J :=
  ⟨fun h _ ↦ h ▸ Iff.rfl, fun h ↦ by
    rw [hI.eq_span_monomial, hJ.eq_span_monomial]; congr 1; ext p; simp [h]⟩

/-- The zero ideal `⊥` is a monomial ideal. -/
@[simp] theorem isMonomialIdeal_bot : IsMonomialIdeal (⊥ : Ideal (MvPolynomial ι R)) := by
  rw [isMonomialIdeal_iff]; intro f hf; rw [Ideal.mem_bot.mp hf]; simp

/-- The unit ideal `⊤` is a monomial ideal. -/
@[simp] theorem isMonomialIdeal_top : IsMonomialIdeal (⊤ : Ideal (MvPolynomial ι R)) :=
  fun _ _ _ _ ↦ Submodule.mem_top

/-- Binary sums of monomial ideals are monomial ideals. -/
theorem IsMonomialIdeal.sup {I J : Ideal (MvPolynomial ι R)}
    (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) : IsMonomialIdeal (I ⊔ J) := by
  obtain ⟨M₁, rfl⟩ := isMonomialIdeal_iff_exists_span.mp hI
  obtain ⟨M₂, rfl⟩ := isMonomialIdeal_iff_exists_span.mp hJ
  rw [← Ideal.span_union, ← Set.image_union]; exact isMonomialIdeal_span_monomial_image (M₁ ∪ M₂)

/-- Binary intersections of monomial ideals are monomial ideals. -/
theorem IsMonomialIdeal.inf {I J : Ideal (MvPolynomial ι R)}
    (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) : IsMonomialIdeal (I ⊓ J) :=
  fun _ hf m hm ↦ ⟨isMonomialIdeal_iff.mp hI hf.1 m hm, isMonomialIdeal_iff.mp hJ hf.2 m hm⟩

/-- Arbitrary suprema of monomial ideals are monomial ideals. -/
theorem isMonomialIdeal_iSup {κ : Sort*} {I : κ → Ideal (MvPolynomial ι R)}
    (hI : ∀ k, IsMonomialIdeal (I k)) : IsMonomialIdeal (⨆ k, I k) := by
  rw [isMonomialIdeal_iff_exists_span]
  refine ⟨⋃ k, {m : ι →₀ ℕ | monomial m (1 : R) ∈ I k}, ?_⟩
  rw [Set.image_iUnion, Ideal.span_iUnion]; exact iSup_congr fun k ↦ (hI k).eq_span_monomial

/-- Arbitrary infima of monomial ideals are monomial ideals. -/
theorem isMonomialIdeal_iInf {κ : Sort*} {I : κ → Ideal (MvPolynomial ι R)}
    (hI : ∀ k, IsMonomialIdeal (I k)) : IsMonomialIdeal (⨅ k, I k) := by
  rw [isMonomialIdeal_iff]; intro f hf m hm; rw [Ideal.mem_iInf] at hf ⊢
  exact fun k ↦ isMonomialIdeal_iff.mp (hI k) (hf k) m hm

/-- Over `[Nontrivial R]`, `monomial m 1 ∈ I ⊔ J ↔ monomial m 1 ∈ I ∨ monomial m 1 ∈ J`. -/
theorem IsMonomialIdeal.monomial_mem_sup_iff [Nontrivial R] {I J : Ideal (MvPolynomial ι R)}
    (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) {m : ι →₀ ℕ} :
    monomial m (1 : R) ∈ I ⊔ J ↔ monomial m (1 : R) ∈ I ∨ monomial m (1 : R) ∈ J := by
  classical
  refine ⟨fun hmem ↦ ?_, fun h ↦ h.elim Ideal.mem_sup_left Ideal.mem_sup_right⟩
  rw [hI.eq_span_monomial, hJ.eq_span_monomial, ← Ideal.span_union, ← Set.image_union,
    mem_ideal_span_monomial_image] at hmem
  obtain ⟨s, hs, hsm⟩ := hmem m (by rw [support_monomial, ite_eq_right one_ne_zero]; simp)
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hsm
  have hmul : monomial (s + d) (1 : R) = monomial d 1 * monomial s 1 := by
    rw [monomial_mul_monomial, mul_one, add_comm]
  exact hmul ▸ hs.imp (Ideal.mul_mem_left _ _) (Ideal.mul_mem_left _ _)

/-- `I` is a squarefree monomial ideal if `I = Ideal.span (squarefreeMonomial R '' s)`. -/
def IsSquarefreeMonomialIdeal (I : Ideal (MvPolynomial ι R)) : Prop :=
  ∃ s : Set (Finset ι), I = Ideal.span ((squarefreeMonomial R) '' s)

/-- Definitional expansion of `MvPolynomial.IsSquarefreeMonomialIdeal`. -/
lemma isSquarefreeMonomialIdeal_def (I : Ideal (MvPolynomial ι R)) :
    IsSquarefreeMonomialIdeal I =
      (∃ s : Set (Finset ι), I = Ideal.span ((squarefreeMonomial R) '' s)) := (rfl)

/-- Characterization of `MvPolynomial.IsSquarefreeMonomialIdeal` as a squarefree-monomial span. -/
@[grind =] lemma isSquarefreeMonomialIdeal_iff {I : Ideal (MvPolynomial ι R)} :
    IsSquarefreeMonomialIdeal I ↔
      ∃ s : Set (Finset ι), I = Ideal.span ((squarefreeMonomial R) '' s) := Iff.rfl

/-- An ideal spanned by `squarefreeMonomial R '' s` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_span_image (s : Set (Finset ι)) :
    IsSquarefreeMonomialIdeal (Ideal.span ((squarefreeMonomial R) '' s)) := ⟨s, rfl⟩

/-- Every squarefree monomial ideal is a monomial ideal. -/
theorem IsSquarefreeMonomialIdeal.isMonomialIdeal {I : Ideal (MvPolynomial ι R)}
    (hI : IsSquarefreeMonomialIdeal I) : IsMonomialIdeal I := by
  obtain ⟨s, rfl⟩ := hI
  refine isMonomialIdeal_iff_exists_span.mpr
    ⟨(fun S : Finset ι ↦ S.sum fun i ↦ Finsupp.single i 1) '' s, ?_⟩
  congr 1; ext p; simp [Set.mem_image, squarefreeMonomial_eq_monomial]

/-- The zero ideal `⊥` is a squarefree monomial ideal. -/
@[simp] theorem isSquarefreeMonomialIdeal_bot :
    IsSquarefreeMonomialIdeal (⊥ : Ideal (MvPolynomial ι R)) := ⟨∅, by simp⟩

/-- The unit ideal `⊤` is a squarefree monomial ideal. -/
@[simp] theorem isSquarefreeMonomialIdeal_top :
    IsSquarefreeMonomialIdeal (⊤ : Ideal (MvPolynomial ι R)) :=
  ⟨{∅}, by simp [Ideal.span_singleton_one]⟩

/-- Binary sums of squarefree monomial ideals are squarefree monomial ideals. -/
theorem IsSquarefreeMonomialIdeal.sup {I J : Ideal (MvPolynomial ι R)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) :
    IsSquarefreeMonomialIdeal (I ⊔ J) := by
  obtain ⟨s₁, rfl⟩ := hI; obtain ⟨s₂, rfl⟩ := hJ
  exact ⟨s₁ ∪ s₂, by rw [Set.image_union, Ideal.span_union]⟩

variable (R) in
/-- `stanleyReisnerIdeal R F` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_stanleyReisnerIdeal (F : LowerSet (Set ι)) :
    IsSquarefreeMonomialIdeal (stanleyReisnerIdeal R F) :=
  ⟨{S : Finset ι | (S : Set ι) ∉ F}, stanleyReisnerIdeal_def R F⟩

variable (R) in
/-- `stanleyReisnerIdeal R F` is a monomial ideal. -/
theorem isMonomialIdeal_stanleyReisnerIdeal (F : LowerSet (Set ι)) :
    IsMonomialIdeal (stanleyReisnerIdeal R F) :=
  (isSquarefreeMonomialIdeal_stanleyReisnerIdeal R F).isMonomialIdeal

section Homogeneous
attribute [local instance] MvPolynomial.gradedAlgebra
/-- Every monomial ideal is homogeneous with respect to `homogeneousSubmodule ι R`. -/
theorem IsMonomialIdeal.isHomogeneous {I : Ideal (MvPolynomial ι R)} (hI : IsMonomialIdeal I) :
    I.IsHomogeneous (homogeneousSubmodule ι R) := by
  rw [hI.eq_span_monomial]; refine Ideal.homogeneous_span (homogeneousSubmodule ι R) _ ?_
  rintro _ ⟨m, _, rfl⟩; exact ⟨m.degree, isHomogeneous_monomial 1 rfl⟩

variable (R) in
/-- `stanleyReisnerIdeal R F` is homogeneous with respect to `homogeneousSubmodule ι R`. -/
theorem isHomogeneous_stanleyReisnerIdeal (F : LowerSet (Set ι)) :
    (stanleyReisnerIdeal R F).IsHomogeneous (homogeneousSubmodule ι R) :=
  (isMonomialIdeal_stanleyReisnerIdeal R F).isHomogeneous

/-- Every squarefree monomial ideal is homogeneous with respect to `homogeneousSubmodule ι R`. -/
theorem IsSquarefreeMonomialIdeal.isHomogeneous {I : Ideal (MvPolynomial ι R)}
    (hI : IsSquarefreeMonomialIdeal I) : I.IsHomogeneous (homogeneousSubmodule ι R) :=
  hI.isMonomialIdeal.isHomogeneous
end Homogeneous

/-- Stanley–Reisner complex `{S | ∀ σ ⊆ S, squarefreeMonomial R σ ∉ I}` of `I`. -/
def stanleyReisnerComplex (I : Ideal (MvPolynomial ι R)) : LowerSet (Set ι) :=
  ⟨{S : Set ι | ∀ ⦃σ : Finset ι⦄, (σ : Set ι) ⊆ S → squarefreeMonomial R σ ∉ I},
    fun _ _ hTS hS _ hσT ↦ hS (hσT.trans hTS)⟩

/-- Definitional formula for `MvPolynomial.stanleyReisnerComplex`. -/
lemma stanleyReisnerComplex_def (I : Ideal (MvPolynomial ι R)) :
    stanleyReisnerComplex I =
      ⟨{S : Set ι | ∀ ⦃σ : Finset ι⦄, (σ : Set ι) ⊆ S → squarefreeMonomial R σ ∉ I},
        fun _ _ hTS hS _ hσT ↦ hS (hσT.trans hTS)⟩ := (rfl)

/-- Underlying carrier set of `stanleyReisnerComplex I`. -/
@[simp] lemma coe_stanleyReisnerComplex (I : Ideal (MvPolynomial ι R)) :
    (stanleyReisnerComplex I : Set (Set ι)) =
      {S : Set ι | ∀ ⦃σ : Finset ι⦄, (σ : Set ι) ⊆ S → squarefreeMonomial R σ ∉ I} := (rfl)

/-- Membership criterion for `stanleyReisnerComplex I`: no finite subset has its squarefree
monomial in `I`. -/
@[grind =] lemma mem_stanleyReisnerComplex_iff {I : Ideal (MvPolynomial ι R)} {S : Set ι} :
    S ∈ stanleyReisnerComplex I ↔
      ∀ ⦃σ : Finset ι⦄, (σ : Set ι) ⊆ S → squarefreeMonomial R σ ∉ I := Iff.rfl

/-- A finite subset `σ` belongs to `stanleyReisnerComplex I` iff `squarefreeMonomial R σ ∉ I`. -/
@[simp, grind =] theorem coe_mem_stanleyReisnerComplex_iff {I : Ideal (MvPolynomial ι R)}
    {σ : Finset ι} :
    (σ : Set ι) ∈ stanleyReisnerComplex I ↔ squarefreeMonomial R σ ∉ I := by
  refine ⟨fun h ↦ h Set.Subset.rfl, fun hnot τ hτσ hmem ↦ hnot ?_⟩
  obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset R (Finset.coe_subset.mp hτσ)
  exact hq ▸ Ideal.mul_mem_right q _ hmem

/-- `stanleyReisnerComplex I` is determined by its finite faces. -/
@[simp] theorem toSetLowerSet_ofSetLowerSet_stanleyReisnerComplex
    (I : Ideal (MvPolynomial ι R)) :
    (stanleyReisnerComplex I).ofSetLowerSet.toSetLowerSet = stanleyReisnerComplex I :=
  SetLike.ext fun _ ↦ forall₂_congr fun _ _ ↦ coe_mem_stanleyReisnerComplex_iff

/-- `stanleyReisnerComplex` reverses inclusion of ideals. -/
theorem stanleyReisnerComplex_anti :
    Antitone (stanleyReisnerComplex : Ideal (MvPolynomial ι R) → LowerSet (Set ι)) :=
  fun _ _ hIJ _ hS _ hσ hmem ↦ hS hσ (hIJ hmem)

/-- The Stanley–Reisner complex of `⊤` is `⊥`. -/
@[simp, grind =] theorem stanleyReisnerComplex_top :
    stanleyReisnerComplex (⊤ : Ideal (MvPolynomial ι R)) = ⊥ :=
  SetLike.ext fun _ ↦
    ⟨fun h ↦ (mem_stanleyReisnerComplex_iff.mp h (by simp : ((∅ : Finset ι) : Set ι) ⊆ _)
      Submodule.mem_top).elim, False.elim⟩

/-- Over `[Nontrivial R]`, the Stanley–Reisner complex of `⊥` is `⊤`. -/
@[simp, grind =] theorem stanleyReisnerComplex_bot [Nontrivial R] :
    stanleyReisnerComplex (⊥ : Ideal (MvPolynomial ι R)) = ⊤ := by
  refine SetLike.ext fun _ ↦ ⟨fun _ ↦ LowerSet.mem_top, fun _ σ _ hmem ↦ ?_⟩
  have hsupp := congrArg MvPolynomial.support (Ideal.mem_bot.mp hmem : squarefreeMonomial R σ = 0)
  rw [support_squarefreeMonomial, support_zero] at hsupp
  exact (Finset.singleton_nonempty _).ne_empty hsupp

/-- Binary intersection of ideals maps to the binary supremum of Stanley–Reisner complexes. -/
@[simp, grind =] theorem stanleyReisnerComplex_inf (I J : Ideal (MvPolynomial ι R)) :
    stanleyReisnerComplex (I ⊓ J) = stanleyReisnerComplex I ⊔ stanleyReisnerComplex J := by
  classical
  refine SetLike.ext fun S ↦ ?_
  simp only [LowerSet.mem_sup_iff, mem_stanleyReisnerComplex_iff]
  refine ⟨fun h ↦ ?_, fun h σ hσ hmem ↦ h.elim (fun hI ↦ hI hσ hmem.1) (fun hJ ↦ hJ hσ hmem.2)⟩
  by_contra! hnot; obtain ⟨⟨σ₁, hσ₁S, hσ₁I⟩, ⟨σ₂, hσ₂S, hσ₂J⟩⟩ := hnot
  obtain ⟨q₁, hq₁⟩ := squarefreeMonomial_dvd_of_subset R (Finset.subset_union_left (s₂ := σ₂))
  obtain ⟨q₂, hq₂⟩ := squarefreeMonomial_dvd_of_subset R (Finset.subset_union_right (s₁ := σ₁))
  exact h (Finset.coe_union σ₁ σ₂ ▸ Set.union_subset hσ₁S hσ₂S)
    ⟨hq₁ ▸ Ideal.mul_mem_right q₁ I hσ₁I, hq₂ ▸ Ideal.mul_mem_right q₂ J hσ₂J⟩

/-- Over `[Nontrivial R]`, `stanleyReisnerComplex (I ⊔ J)` is `stanleyReisnerComplex I ⊓` `J`. -/
theorem stanleyReisnerComplex_sup [Nontrivial R] {I J : Ideal (MvPolynomial ι R)}
    (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    stanleyReisnerComplex (I ⊔ J) = stanleyReisnerComplex I ⊓ stanleyReisnerComplex J := by
  refine SetLike.ext fun S ↦ ?_
  simp only [LowerSet.mem_inf_iff, mem_stanleyReisnerComplex_iff]
  refine ⟨fun h ↦ ⟨fun _ hσ hmem ↦ h hσ (Ideal.mem_sup_left hmem),
      fun _ hσ hmem ↦ h hσ (Ideal.mem_sup_right hmem)⟩, fun ⟨hSI, hSJ⟩ σ hσ hmem ↦ ?_⟩
  rw [squarefreeMonomial_eq_monomial] at hmem
  exact ((hI.monomial_mem_sup_iff hJ).mp hmem).elim
    (fun hmemI ↦ hSI hσ (by rwa [squarefreeMonomial_eq_monomial]))
    (fun hmemJ ↦ hSJ hσ (by rwa [squarefreeMonomial_eq_monomial]))

/-- `stanleyReisnerIdeal R` of `stanleyReisnerComplex (span (squarefreeMonomial R '' s))`. -/
@[simp, grind =] theorem stanleyReisnerIdeal_stanleyReisnerComplex_span (s : Set (Finset ι)) :
    stanleyReisnerIdeal R (stanleyReisnerComplex (Ideal.span ((squarefreeMonomial R) '' s))) =
      Ideal.span ((squarefreeMonomial R) '' s) := by
  refine le_antisymm (by
    rw [stanleyReisnerIdeal_def, Ideal.span_le]; rintro _ ⟨σ, hσ, rfl⟩
    change (σ : Set ι) ∉ stanleyReisnerComplex (Ideal.span ((squarefreeMonomial R) '' s)) at hσ
    rwa [coe_mem_stanleyReisnerComplex_iff, not_not] at hσ) (Ideal.span_le.mpr ?_)
  rintro _ ⟨σ, hσ, rfl⟩; refine squarefreeMonomial_mem_stanleyReisnerIdeal R ?_
  rw [coe_mem_stanleyReisnerComplex_iff, not_not]; exact Ideal.subset_span ⟨σ, hσ, rfl⟩

/-- `I` is a squarefree monomial ideal iff `stanleyReisnerIdeal R (stanleyReisnerComplex I) = I`. -/
theorem isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq {I : Ideal (MvPolynomial ι R)} :
    IsSquarefreeMonomialIdeal I ↔ stanleyReisnerIdeal R (stanleyReisnerComplex I) = I :=
  ⟨fun ⟨s, hs⟩ ↦ hs ▸ stanleyReisnerIdeal_stanleyReisnerComplex_span s,
    fun h ↦ h ▸ isSquarefreeMonomialIdeal_stanleyReisnerIdeal R (stanleyReisnerComplex I)⟩

/-- Binary intersections of squarefree monomial ideals are squarefree monomial ideals. -/
theorem IsSquarefreeMonomialIdeal.inf {I J : Ideal (MvPolynomial ι R)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) :
    IsSquarefreeMonomialIdeal (I ⊓ J) := by
  rw [← isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hI,
    ← isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hJ, ← stanleyReisnerIdeal_sup]
  exact isSquarefreeMonomialIdeal_stanleyReisnerIdeal R _

/-- Arbitrary infima of squarefree monomial ideals are squarefree monomial ideals. -/
theorem isSquarefreeMonomialIdeal_iInf {κ : Sort*} {I : κ → Ideal (MvPolynomial ι R)}
    (hI : ∀ k, IsSquarefreeMonomialIdeal (I k)) : IsSquarefreeMonomialIdeal (⨅ k, I k) := by
  have heq : (⨅ k, I k) = stanleyReisnerIdeal R (⨆ k, stanleyReisnerComplex (I k)) := by
    rw [stanleyReisnerIdeal_iSup]
    exact iInf_congr fun k ↦ (isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp (hI k)).symm
  exact heq ▸ isSquarefreeMonomialIdeal_stanleyReisnerIdeal R _

/-- Arbitrary suprema of squarefree monomial ideals are squarefree monomial ideals. -/
theorem isSquarefreeMonomialIdeal_iSup {κ : Sort*} {I : κ → Ideal (MvPolynomial ι R)}
    (hI : ∀ k, IsSquarefreeMonomialIdeal (I k)) : IsSquarefreeMonomialIdeal (⨆ k, I k) := by
  refine ⟨⋃ k, {σ : Finset ι | (σ : Set ι) ∉ stanleyReisnerComplex (I k)}, ?_⟩
  rw [Set.image_iUnion, Ideal.span_iUnion]
  exact iSup_congr fun k ↦ by
    rw [← stanleyReisnerIdeal_def, isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp (hI k)]

section GaloisBijection
variable (R) [Nontrivial R]
/-- Over `[Nontrivial R]`, `(stanleyReisnerComplex (stanleyReisnerIdeal R F)).ofSetLowerSet`
equals `F.ofSetLowerSet`. -/
@[simp, grind =] theorem ofSetLowerSet_stanleyReisnerComplex_stanleyReisnerIdeal
    (F : LowerSet (Set ι)) :
    (stanleyReisnerComplex (stanleyReisnerIdeal R F)).ofSetLowerSet = F.ofSetLowerSet :=
  SetLike.ext fun _ ↦ by
    rw [LowerSet.mem_ofSetLowerSet, coe_mem_stanleyReisnerComplex_iff,
      squarefreeMonomial_notMem_stanleyReisnerIdeal_iff, LowerSet.mem_ofSetLowerSet]

/-- Over `[Nontrivial R]`, `stanleyReisnerComplex (stanleyReisnerIdeal R Δ.toSetLowerSet)` is
`Δ.toSetLowerSet`. -/
@[simp, grind =] theorem stanleyReisnerComplex_stanleyReisnerIdeal_toSetLowerSet
    (Δ : LowerSet (Finset ι)) :
    stanleyReisnerComplex (stanleyReisnerIdeal R Δ.toSetLowerSet) = Δ.toSetLowerSet := by
  rw [← toSetLowerSet_ofSetLowerSet_stanleyReisnerComplex,
    ofSetLowerSet_stanleyReisnerComplex_stanleyReisnerIdeal, LowerSet.ofSetLowerSet_toSetLowerSet]

/-- Over `[Nontrivial R]`,
`stanleyReisnerIdeal R Δ₁.toSetLowerSet ≤ stanleyReisnerIdeal R Δ₂.toSetLowerSet` iff `Δ₂ ≤ Δ₁`. -/
@[simp, grind =] theorem stanleyReisnerIdeal_toSetLowerSet_le_iff {Δ₁ Δ₂ : LowerSet (Finset ι)} :
    stanleyReisnerIdeal R Δ₁.toSetLowerSet ≤ stanleyReisnerIdeal R Δ₂.toSetLowerSet ↔ Δ₂ ≤ Δ₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ stanleyReisnerIdeal_anti R (LowerSet.toSetLowerSet_mono h)⟩
  rw [← LowerSet.toSetLowerSet_le_toSetLowerSet_iff,
    ← stanleyReisnerComplex_stanleyReisnerIdeal_toSetLowerSet R Δ₂,
    ← stanleyReisnerComplex_stanleyReisnerIdeal_toSetLowerSet R Δ₁]
  exact stanleyReisnerComplex_anti h

variable (ι) in
/-- Bundled order-reversing Galois bijection between `LowerSet (Finset ι)` and squarefree monomial
ideals of `MvPolynomial ι R`. -/
noncomputable def stanleyReisnerOrderIso :
    LowerSet (Finset ι) ≃o {I : Ideal (MvPolynomial ι R) // IsSquarefreeMonomialIdeal I}ᵒᵈ where
  toFun Δ := OrderDual.toDual
    ⟨stanleyReisnerIdeal R Δ.toSetLowerSet,
      isSquarefreeMonomialIdeal_stanleyReisnerIdeal R Δ.toSetLowerSet⟩
  invFun I := (stanleyReisnerComplex (OrderDual.ofDual I).val).ofSetLowerSet
  left_inv Δ := by simp
  right_inv I := OrderDual.toDual.injective <| Subtype.ext <|
    (congrArg (stanleyReisnerIdeal R)
      (toSetLowerSet_ofSetLowerSet_stanleyReisnerComplex (OrderDual.ofDual I).val)).trans
      (isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp (OrderDual.ofDual I).property)
  map_rel_iff' := stanleyReisnerIdeal_toSetLowerSet_le_iff R

variable (ι) in
/-- Definitional formula for `MvPolynomial.stanleyReisnerOrderIso`. -/
lemma stanleyReisnerOrderIso_def :
    stanleyReisnerOrderIso R ι =
      { toFun := fun Δ ↦ OrderDual.toDual
          ⟨stanleyReisnerIdeal R Δ.toSetLowerSet,
            isSquarefreeMonomialIdeal_stanleyReisnerIdeal R Δ.toSetLowerSet⟩
        invFun := fun I ↦ (stanleyReisnerComplex (OrderDual.ofDual I).val).ofSetLowerSet
        left_inv := fun Δ ↦ by simp
        right_inv := fun I ↦ OrderDual.toDual.injective <| Subtype.ext <|
          (congrArg (stanleyReisnerIdeal R)
            (toSetLowerSet_ofSetLowerSet_stanleyReisnerComplex (OrderDual.ofDual I).val)).trans
            (isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp (OrderDual.ofDual I).property)
        map_rel_iff' := stanleyReisnerIdeal_toSetLowerSet_le_iff R } := (rfl)

/-- Underlying ideal of `MvPolynomial.stanleyReisnerOrderIso R ι Δ`. -/
@[grind =] lemma coe_ofDual_stanleyReisnerOrderIso_apply (Δ : LowerSet (Finset ι)) :
    ((OrderDual.ofDual (stanleyReisnerOrderIso R ι Δ)).val : Ideal (MvPolynomial ι R)) =
      stanleyReisnerIdeal R Δ.toSetLowerSet := (rfl)

/-- Forward evaluation of `MvPolynomial.stanleyReisnerOrderIso R ι`. -/
@[simp, grind =] lemma stanleyReisnerOrderIso_apply (Δ : LowerSet (Finset ι)) :
    stanleyReisnerOrderIso R ι Δ =
      OrderDual.toDual ⟨stanleyReisnerIdeal R Δ.toSetLowerSet,
        isSquarefreeMonomialIdeal_stanleyReisnerIdeal R Δ.toSetLowerSet⟩ := (rfl)

/-- Inverse evaluation of `MvPolynomial.stanleyReisnerOrderIso R ι`. -/
@[simp, grind =] lemma stanleyReisnerOrderIso_symm_apply
    (I : {I : Ideal (MvPolynomial ι R) // IsSquarefreeMonomialIdeal I}ᵒᵈ) :
    (stanleyReisnerOrderIso R ι).symm I =
      (stanleyReisnerComplex (OrderDual.ofDual I).val).ofSetLowerSet := (rfl)
end GaloisBijection
end MonomialIdeals

section RadicalSquarefree
variable {R : Type*} [CommRing R] [IsReduced R] {ι : Type*}
/-- Over any reduced commutative ring `R`, every squarefree monomial ideal is radical. -/
theorem IsSquarefreeMonomialIdeal.isRadical {I : Ideal (MvPolynomial ι R)}
    (hI : IsSquarefreeMonomialIdeal I) : I.IsRadical := by
  rw [← isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hI]
  exact stanleyReisnerIdeal_isRadical R (stanleyReisnerComplex I)
end RadicalSquarefree

section CoordVarIdealAndAlexanderDual
variable (R : Type*) [CommSemiring R] {ι : Type*}
/-- Coordinate variable ideal `Ideal.span (X '' S)` generated by `{X i | i ∈ S}`. -/
noncomputable def coordVarIdeal (S : Set ι) : Ideal (MvPolynomial ι R) := Ideal.span (X '' S)

/-- Definitional formula for `MvPolynomial.coordVarIdeal`. -/
lemma coordVarIdeal_def (S : Set ι) : coordVarIdeal R S = Ideal.span (X '' S) := (rfl)

/-- Membership criterion for `coordVarIdeal R S`: every monomial in `f.support` involves a variable
from `S`. -/
@[simp, grind =] theorem mem_coordVarIdeal_iff {S : Set ι} {f : MvPolynomial ι R} :
    f ∈ coordVarIdeal R S ↔ ∀ m ∈ f.support, ∃ i ∈ S, m i ≠ 0 := mem_ideal_span_X_image

/-- The coordinate variable ideal of `∅` is `⊥`. -/
@[simp, grind =] theorem coordVarIdeal_empty : coordVarIdeal R (∅ : Set ι) = ⊥ := by
  rw [coordVarIdeal_def, Set.image_empty, Ideal.span_empty]

/-- `coordVarIdeal R Set.univ` coincides with `idealOfVars ι R`. -/
@[simp] theorem coordVarIdeal_univ : coordVarIdeal R (Set.univ : Set ι) = idealOfVars ι R := by
  rw [coordVarIdeal_def, Set.image_univ]

/-- `coordVarIdeal R` sends unions of variable sets to ideal suprema. -/
@[simp, grind =] theorem coordVarIdeal_union (S T : Set ι) :
    coordVarIdeal R (S ∪ T) = coordVarIdeal R S ⊔ coordVarIdeal R T := by
  rw [coordVarIdeal_def, Set.image_union, Ideal.span_union, ← coordVarIdeal_def,
    ← coordVarIdeal_def]

/-- `coordVarIdeal R` is monotone in the variable subset. -/
theorem coordVarIdeal_mono : Monotone (coordVarIdeal R : Set ι → Ideal (MvPolynomial ι R)) :=
  fun _ _ hST ↦ Ideal.span_mono (Set.image_mono hST)

/-- Every coordinate variable ideal `coordVarIdeal R S` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_coordVarIdeal (S : Set ι) :
    IsSquarefreeMonomialIdeal (coordVarIdeal R S) := by
  refine ⟨(fun i : ι ↦ ({i} : Finset ι)) '' S, ?_⟩
  rw [coordVarIdeal_def]; congr 1; ext p; simp [Set.mem_image]

/-- Every coordinate variable ideal `coordVarIdeal R S` is a monomial ideal. -/
theorem isMonomialIdeal_coordVarIdeal (S : Set ι) : IsMonomialIdeal (coordVarIdeal R S) :=
  (isSquarefreeMonomialIdeal_coordVarIdeal R S).isMonomialIdeal

/-- Over `[Nontrivial R] [NoZeroDivisors R]`, `coordVarIdeal R S` is a prime ideal. -/
theorem isPrime_coordVarIdeal [Nontrivial R] [NoZeroDivisors R] (S : Set ι) :
    (coordVarIdeal R S).IsPrime := span_X_image_isPrime S

/-- `stanleyReisnerIdeal R F` equals `⨅ S ∈ F, coordVarIdeal R Sᶜ`. -/
theorem stanleyReisnerIdeal_eq_iInf_coordVarIdeal_compl (F : LowerSet (Set ι)) :
    stanleyReisnerIdeal R F = ⨅ S ∈ F, coordVarIdeal R Sᶜ :=
  stanleyReisnerIdeal_eq_iInf_span_X_compl R F

/-- Unconditional Alexander-dual non-face prime intersection for `Δ : LowerSet (Finset ι)`. -/
theorem stanleyReisnerIdeal_alexanderDual_toSetLowerSet_eq_iInf_notMem
    (Δ : LowerSet (Finset ι)) :
    stanleyReisnerIdeal R Δ.toSetLowerSet.alexanderDual =
      ⨅ (T : Finset ι) (_ : T ∉ Δ), coordVarIdeal R (T : Set ι) := by
  ext f
  simp only [mem_stanleyReisnerIdeal_iff, LowerSet.mem_alexanderDual_iff, not_not,
    LowerSet.mem_toSetLowerSet, Ideal.mem_iInf, mem_coordVarIdeal_iff]
  refine ⟨fun hf T hTΔ m hm ↦ ?_, fun hf m hm T hTsub ↦ ?_⟩
  · by_contra! hzero; refine hTΔ (hf m hm fun i hi ↦ ?_)
    rw [Set.mem_compl_iff, Finset.mem_coe, Finsupp.mem_support_iff, not_not]; exact hzero i hi
  · by_contra hTΔ; obtain ⟨i, hiT, hmi⟩ := hf T hTΔ m hm
    exact (hTsub hiT) (Finsupp.mem_support_iff.mpr hmi)

/-- Alexander-dual minimal-non-face prime intersection for `Δ : LowerSet (Finset ι)`. -/
theorem stanleyReisnerIdeal_alexanderDual_toSetLowerSet_eq_iInf_isMinimalNonFace
    (Δ : LowerSet (Finset ι)) :
    stanleyReisnerIdeal R Δ.toSetLowerSet.alexanderDual =
      ⨅ (T : Finset ι) (_ : Δ.toSetLowerSet.IsMinimalNonFace T), coordVarIdeal R (T : Set ι) := by
  rw [stanleyReisnerIdeal_alexanderDual_toSetLowerSet_eq_iInf_notMem]
  refine le_antisymm
    (le_iInf₂ fun T hTmin ↦ iInf₂_le T
      (LowerSet.mem_toSetLowerSet_coe.not.mp (LowerSet.isMinimalNonFace_iff.mp hTmin).1))
    (le_iInf₂ fun S hSΔ ↦ ?_)
  obtain ⟨T, hTS, hTmin⟩ :=
    LowerSet.exists_subset_isMinimalNonFace (LowerSet.mem_toSetLowerSet_coe.not.mpr hSΔ)
  exact (iInf₂_le T hTmin).trans (coordVarIdeal_mono R (Finset.coe_subset.mpr hTS))

/-- Over `[Finite ι]`, `stanleyReisnerIdeal R F.alexanderDual` is `⨅` over finite non-faces. -/
theorem stanleyReisnerIdeal_alexanderDual_eq_iInf_notMem [Finite ι] (F : LowerSet (Set ι)) :
    stanleyReisnerIdeal R F.alexanderDual =
      ⨅ (T : Finset ι) (_ : (T : Set ι) ∉ F), coordVarIdeal R (T : Set ι) := by
  conv_lhs => rw [← F.toSetLowerSet_ofSetLowerSet]
  simpa using stanleyReisnerIdeal_alexanderDual_toSetLowerSet_eq_iInf_notMem R F.ofSetLowerSet

/-- Over `[Finite ι]`, `stanleyReisnerIdeal R F.alexanderDual` is the minimal-non-face `⨅`. -/
theorem stanleyReisnerIdeal_alexanderDual_eq_iInf_isMinimalNonFace [Finite ι]
    (F : LowerSet (Set ι)) :
    stanleyReisnerIdeal R F.alexanderDual =
      ⨅ (T : Finset ι) (_ : F.IsMinimalNonFace T), coordVarIdeal R (T : Set ι) := by
  conv_lhs => rw [← F.toSetLowerSet_ofSetLowerSet]
  simpa [F.toSetLowerSet_ofSetLowerSet] using
    stanleyReisnerIdeal_alexanderDual_toSetLowerSet_eq_iInf_isMinimalNonFace R F.ofSetLowerSet

/-- `stanleyReisnerIdeal R F.alexanderDual` is spanned by monomials of complements of facets. -/
theorem stanleyReisnerIdeal_alexanderDual_eq_span_isFacet_compl (F : LowerSet (Set ι)) :
    stanleyReisnerIdeal R F.alexanderDual =
      Ideal.span ((squarefreeMonomial R) '' {T : Finset ι | F.IsFacet (T : Set ι)ᶜ}) := by
  rw [stanleyReisnerIdeal_eq_span_isMinimalNonFace]
  congr 2; ext T; exact LowerSet.isFacet_compl_iff_isMinimalNonFace_alexanderDual.symm

/-- Over `[Finite ι]`, `stanleyReisnerIdeal R F` is `⨅` of `coordVarIdeal R Sᶜ` over facets `S`. -/
theorem stanleyReisnerIdeal_eq_iInf_isFacet_coordVarIdeal_compl [Finite ι]
    (F : LowerSet (Set ι)) :
    stanleyReisnerIdeal R F = ⨅ (S : Set ι) (_ : F.IsFacet S), coordVarIdeal R Sᶜ := by
  rw [stanleyReisnerIdeal_eq_iInf_coordVarIdeal_compl]
  refine le_antisymm (le_iInf₂ fun S hS ↦ iInf₂_le S hS.1) (le_iInf₂ fun S hSF ↦ ?_)
  obtain ⟨M, hSM, hMfacet⟩ := LowerSet.exists_subset_isFacet hSF
  exact (iInf₂_le M hMfacet).trans (coordVarIdeal_mono R (Set.compl_subset_compl.mpr hSM))
end CoordVarIdealAndAlexanderDual

section SupportedAndBasis
variable {R : Type*} {ι : Type*}

section Semiring
variable (R) [CommSemiring R]
/-- `R`-submodule of `MvPolynomial ι R` of polynomials whose monomials have support in `F`. -/
noncomputable def faceSupportedSubmodule (F : LowerSet (Set ι)) : Submodule R (MvPolynomial ι R) :=
  AddMonoidAlgebra.supported R R {m : ι →₀ ℕ | (m.support : Set ι) ∈ F}

/-- Definitional formula for `faceSupportedSubmodule R F`. -/
lemma faceSupportedSubmodule_def (F : LowerSet (Set ι)) :
    faceSupportedSubmodule R F =
      AddMonoidAlgebra.supported R R {m : ι →₀ ℕ | (m.support : Set ι) ∈ F} := (rfl)

/-- `faceSupportedSubmodule R F` is spanned by `{monomial m 1 | (m.support : Set ι) ∈ F}`. -/
theorem faceSupportedSubmodule_eq_span (F : LowerSet (Set ι)) :
    faceSupportedSubmodule R F =
      Submodule.span R ((fun m : ι →₀ ℕ ↦ monomial m (1 : R)) ''
        {m : ι →₀ ℕ | (m.support : Set ι) ∈ F}) := by
  rw [faceSupportedSubmodule_def, AddMonoidAlgebra.supported_eq_span_single]; rfl

/-- Membership criterion for `faceSupportedSubmodule R F` via monomial supports. -/
@[grind =] theorem mem_faceSupportedSubmodule_iff {F : LowerSet (Set ι)}
    {f : MvPolynomial ι R} :
    f ∈ faceSupportedSubmodule R F ↔ ∀ m ∈ f.support, (m.support : Set ι) ∈ F :=
  AddMonoidAlgebra.mem_supported

/-- Coefficient vanishing criterion for `faceSupportedSubmodule R F`. -/
theorem mem_faceSupportedSubmodule_iff_coeff {F : LowerSet (Set ι)} {f : MvPolynomial ι R} :
    f ∈ faceSupportedSubmodule R F ↔ ∀ m : ι →₀ ℕ, (m.support : Set ι) ∉ F → f.coeff m = 0 :=
  AddMonoidAlgebra.mem_supported'

/-- If `(m.support : Set ι) ∈ F`, then `monomial m r ∈ faceSupportedSubmodule R F`. -/
theorem monomial_mem_faceSupportedSubmodule {F : LowerSet (Set ι)} {m : ι →₀ ℕ} (r : R)
    (hm : (m.support : Set ι) ∈ F) : monomial m r ∈ faceSupportedSubmodule R F := by
  rw [mem_faceSupportedSubmodule_iff]
  exact fun _ hd ↦ (Finset.mem_singleton.mp (support_monomial_subset hd)) ▸ hm

/-- Over a nontrivial semiring, `monomial m 1 ∈ faceSupportedSubmodule R F ↔ ↑m.support ∈ F`. -/
@[simp, grind =] theorem monomial_one_mem_faceSupportedSubmodule_iff [Nontrivial R]
    {F : LowerSet (Set ι)} {m : ι →₀ ℕ} :
    monomial m (1 : R) ∈ faceSupportedSubmodule R F ↔ (m.support : Set ι) ∈ F := by
  classical
  rw [mem_faceSupportedSubmodule_iff, support_monomial, ite_eq_right one_ne_zero]; simp

/-- The face-supported submodule of the empty lower set `⊥` is `⊥`. -/
@[simp, grind =] theorem faceSupportedSubmodule_bot :
    faceSupportedSubmodule R (⊥ : LowerSet (Set ι)) = ⊥ := by
  ext f; rw [mem_faceSupportedSubmodule_iff, Submodule.mem_bot, ← support_eq_empty,
    Finset.eq_empty_iff_forall_notMem]; simp

/-- The face-supported submodule of the full lower set `⊤` is `⊤`. -/
@[simp, grind =] theorem faceSupportedSubmodule_top :
    faceSupportedSubmodule R (⊤ : LowerSet (Set ι)) = ⊤ := by
  ext f; simp [mem_faceSupportedSubmodule_iff]

/-- `faceSupportedSubmodule R` is monotone in the lower set `F`. -/
theorem faceSupportedSubmodule_mono :
    Monotone (faceSupportedSubmodule R : LowerSet (Set ι) → Submodule R (MvPolynomial ι R)) :=
  fun _ _ hFG _ hf m hm ↦ hFG ((mem_faceSupportedSubmodule_iff R).mp hf m hm)

/-- `R`-linear projection keeping monomials supported in `F` and annihilating all others. -/
noncomputable def faceTruncate (F : LowerSet (Set ι)) :
    MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  let _ := Classical.decPred fun m : ι →₀ ℕ ↦ (m.support : Set ι) ∈ F
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    (Submodule.subtype _ ∘ₗ Finsupp.restrictDom R R {m : ι →₀ ℕ | (m.support : Set ι) ∈ F}) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Definitional formula for `faceTruncate R F`. -/
lemma faceTruncate_def (F : LowerSet (Set ι)) :
    faceTruncate R F =
      let _ := Classical.decPred fun m : ι →₀ ℕ ↦ (m.support : Set ι) ∈ F
      (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
        (Submodule.subtype _ ∘ₗ Finsupp.restrictDom R R {m : ι →₀ ℕ | (m.support : Set ι) ∈ F}) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := (rfl)

/-- Coefficient formula for `faceTruncate R F f` at exponent `m`. -/
theorem coeff_faceTruncate (F : LowerSet (Set ι))
    [DecidablePred fun m : ι →₀ ℕ ↦ (m.support : Set ι) ∈ F]
    (f : MvPolynomial ι R) (m : ι →₀ ℕ) :
    (faceTruncate R F f).coeff m = if (m.support : Set ι) ∈ F then f.coeff m else 0 := by
  let _ := Classical.decPred fun d : ι →₀ ℕ ↦ (d.support : Set ι) ∈ F
  have hdef : (faceTruncate R F f).coeff =
      Finsupp.filter (fun d : ι →₀ ℕ ↦ (d.support : Set ι) ∈ F) f.coeff := rfl
  rw [hdef, Finsupp.filter_apply]; congr

/-- `faceTruncate R F` preserves coefficients at exponents supported in `F`. -/
@[simp] theorem coeff_faceTruncate_of_mem {F : LowerSet (Set ι)} (f : MvPolynomial ι R)
    {m : ι →₀ ℕ} (hm : (m.support : Set ι) ∈ F) :
    (faceTruncate R F f).coeff m = f.coeff m := by
  classical
  rw [coeff_faceTruncate, ite_eq_left hm]

/-- `faceTruncate R F` annihilates coefficients at exponents not supported in `F`. -/
@[simp] theorem coeff_faceTruncate_of_notMem {F : LowerSet (Set ι)} (f : MvPolynomial ι R)
    {m : ι →₀ ℕ} (hm : (m.support : Set ι) ∉ F) :
    (faceTruncate R F f).coeff m = 0 := by
  classical
  rw [coeff_faceTruncate, ite_eq_right hm]

/-- `faceTruncate R F` fixes monomials supported in `F`. -/
@[simp] theorem faceTruncate_monomial_of_mem {F : LowerSet (Set ι)} {m : ι →₀ ℕ} (r : R)
    (hm : (m.support : Set ι) ∈ F) : faceTruncate R F (monomial m r) = monomial m r := by
  classical
  ext d; rw [coeff_faceTruncate, coeff_monomial]
  by_cases hdm : d = m
  · subst hdm; rw [ite_eq_left hm, ite_eq_left rfl]
  · rw [ite_eq_right hdm, ite_self]

/-- `faceTruncate R F` annihilates monomials not supported in `F`. -/
@[simp] theorem faceTruncate_monomial_of_notMem {F : LowerSet (Set ι)} {m : ι →₀ ℕ} (r : R)
    (hm : (m.support : Set ι) ∉ F) : faceTruncate R F (monomial m r) = 0 := by
  classical
  ext d; change (faceTruncate R F (monomial m r)).coeff d = 0
  rw [coeff_faceTruncate]; split_ifs with hd
  · rw [coeff_monomial, ite_eq_right]; rintro rfl; exact hm hd
  · rfl

/-- `faceTruncate R F f` always lies in `faceSupportedSubmodule R F`. -/
theorem faceTruncate_mem_faceSupportedSubmodule (F : LowerSet (Set ι)) (f : MvPolynomial ι R) :
    faceTruncate R F f ∈ faceSupportedSubmodule R F := by
  rw [mem_faceSupportedSubmodule_iff_coeff]; exact fun _ hm ↦ coeff_faceTruncate_of_notMem R f hm

/-- `faceTruncate R F` acts as the identity on `faceSupportedSubmodule R F`. -/
theorem faceTruncate_eq_self_of_mem {F : LowerSet (Set ι)} {f : MvPolynomial ι R}
    (hf : f ∈ faceSupportedSubmodule R F) : faceTruncate R F f = f := by
  classical
  ext m; rw [coeff_faceTruncate]; split_ifs with hm
  · rfl
  · exact ((mem_faceSupportedSubmodule_iff_coeff R).mp hf m hm).symm

/-- `faceTruncate R F` is an idempotent `R`-linear projection. -/
@[simp, grind =] theorem faceTruncate_idem (F : LowerSet (Set ι)) :
    faceTruncate R F ∘ₗ faceTruncate R F = faceTruncate R F :=
  LinearMap.ext fun f ↦
    faceTruncate_eq_self_of_mem R (faceTruncate_mem_faceSupportedSubmodule R F f)

/-- Applying `faceTruncate R F` twice equals applying it once. -/
@[simp, grind =] theorem faceTruncate_faceTruncate (F : LowerSet (Set ι)) (f : MvPolynomial ι R) :
    faceTruncate R F (faceTruncate R F f) = faceTruncate R F f :=
  LinearMap.congr_fun (faceTruncate_idem R F) f

/-- The kernel of `faceTruncate R F` is `(stanleyReisnerIdeal R F).restrictScalars R`. -/
@[simp, grind =] theorem ker_faceTruncate (F : LowerSet (Set ι)) :
    LinearMap.ker (faceTruncate R F) = (stanleyReisnerIdeal R F).restrictScalars R := by
  classical
  ext f; rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_stanleyReisnerIdeal_iff]
  refine ⟨fun h m hm hmem ↦ ?_, fun h ↦ ?_⟩
  · have hc : (faceTruncate R F f).coeff m = 0 := by rw [h]; rfl
    rw [coeff_faceTruncate_of_mem R f hmem] at hc; exact (mem_support_iff.mp hm) hc
  · ext m; change (faceTruncate R F f).coeff m = 0
    rw [coeff_faceTruncate]; split_ifs with hm
    · by_contra hne; exact h m (mem_support_iff.mpr hne) hm
    · rfl

/-- The range of `faceTruncate R F` is `faceSupportedSubmodule R F`. -/
@[simp, grind =] theorem range_faceTruncate (F : LowerSet (Set ι)) :
    LinearMap.range (faceTruncate R F) = faceSupportedSubmodule R F :=
  le_antisymm (by rintro _ ⟨f, rfl⟩; exact faceTruncate_mem_faceSupportedSubmodule R F f)
    (fun f hf ↦ ⟨f, faceTruncate_eq_self_of_mem R hf⟩)
end Semiring

section Ring
variable (R) [CommRing R]
private lemma ker_codRestrict_faceTruncate_le (F : LowerSet (Set ι)) :
    (stanleyReisnerIdeal R F).restrictScalars R ≤
      LinearMap.ker ((faceTruncate R F).codRestrict (faceSupportedSubmodule R F)
        (faceTruncate_mem_faceSupportedSubmodule R F)) := by
  rw [LinearMap.ker_codRestrict, ker_faceTruncate]

private lemma faceTruncate_sub_mem_stanleyReisnerIdeal (F : LowerSet (Set ι))
    (f : MvPolynomial ι R) : faceTruncate R F f - f ∈ stanleyReisnerIdeal R F := by
  rw [← Submodule.restrictScalars_mem R, ← ker_faceTruncate R F, LinearMap.mem_ker,
    map_sub, faceTruncate_faceTruncate, sub_self]

/-- Explicit `R`-linear isomorphism `StanleyReisnerRing R F ≃ₗ[R] faceSupportedSubmodule R F`. -/
noncomputable def stanleyReisnerLinearEquiv (F : LowerSet (Set ι)) :
    StanleyReisnerRing R F ≃ₗ[R] faceSupportedSubmodule R F :=
  LinearEquiv.ofLinearMap
    (((stanleyReisnerIdeal R F).restrictScalars R).liftQ
      ((faceTruncate R F).codRestrict (faceSupportedSubmodule R F)
        (faceTruncate_mem_faceSupportedSubmodule R F))
      (ker_codRestrict_faceTruncate_le R F))
    (((stanleyReisnerIdeal R F).restrictScalars R).mkQ ∘ₗ (faceSupportedSubmodule R F).subtype)
    (LinearMap.ext fun g ↦ Subtype.ext (faceTruncate_eq_self_of_mem R g.property))
    (LinearMap.ext fun x ↦ by
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (faceTruncate R F f) = Submodule.Quotient.mk f
      rw [Submodule.Quotient.eq, Submodule.restrictScalars_mem]
      exact faceTruncate_sub_mem_stanleyReisnerIdeal R F f)

/-- Definitional formula for the forward linear map of `stanleyReisnerLinearEquiv R F`. -/
lemma stanleyReisnerLinearEquiv_def (F : LowerSet (Set ι)) :
    (stanleyReisnerLinearEquiv R F).toLinearMap =
      ((stanleyReisnerIdeal R F).restrictScalars R).liftQ
        ((faceTruncate R F).codRestrict (faceSupportedSubmodule R F)
          (faceTruncate_mem_faceSupportedSubmodule R F))
        (by exact ker_codRestrict_faceTruncate_le R F) := (rfl)

/-- Applying `stanleyReisnerLinearEquiv R F` to a quotient class gives `faceTruncate R F f`. -/
@[simp, grind =] theorem coe_stanleyReisnerLinearEquiv_mk (F : LowerSet (Set ι))
    (f : MvPolynomial ι R) :
    ((stanleyReisnerLinearEquiv R F (stanleyReisnerMk R F f)) : MvPolynomial ι R) =
      faceTruncate R F f := by
  have hmk : stanleyReisnerMk R F f = Submodule.Quotient.mk f := by
    rw [stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_eq_mk]
  rw [hmk]; rfl

/-- The inverse of `stanleyReisnerLinearEquiv R F` sends a supported polynomial to its coset. -/
@[simp, grind =] theorem stanleyReisnerLinearEquiv_symm_apply (F : LowerSet (Set ι))
    (g : faceSupportedSubmodule R F) :
    (stanleyReisnerLinearEquiv R F).symm g = stanleyReisnerMk R F g.val := by
  have hmk : stanleyReisnerMk R F g.val = Submodule.Quotient.mk g.val := by
    rw [stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_eq_mk]
  rw [hmk]; rfl

/-- `R`-linear equivalence `faceSupportedSubmodule R F ≃ₗ[R] ({m // ↑m.support ∈ F} →₀ R)`. -/
noncomputable def faceSupportedSubmoduleEquivFinsupp (F : LowerSet (Set ι)) :
    faceSupportedSubmodule R F ≃ₗ[R] ({m : ι →₀ ℕ // (m.support : Set ι) ∈ F} →₀ R) :=
  (LinearEquiv.ofEq _ _ (faceSupportedSubmodule_def R F)).trans
    (AddMonoidAlgebra.supportedEquivFinsupp {m : ι →₀ ℕ | (m.support : Set ι) ∈ F})

/-- Definitional formula for `faceSupportedSubmoduleEquivFinsupp R F`. -/
lemma faceSupportedSubmoduleEquivFinsupp_def (F : LowerSet (Set ι)) :
    faceSupportedSubmoduleEquivFinsupp R F =
      (LinearEquiv.ofEq _ _ (faceSupportedSubmodule_def R F)).trans
        (AddMonoidAlgebra.supportedEquivFinsupp {m : ι →₀ ℕ | (m.support : Set ι) ∈ F}) := (rfl)

/-- Evaluating `faceSupportedSubmoduleEquivFinsupp R F g` at `m` extracts `g.1.coeff m.1`. -/
@[simp] theorem faceSupportedSubmoduleEquivFinsupp_apply (F : LowerSet (Set ι))
    (g : faceSupportedSubmodule R F) (m : {m : ι →₀ ℕ // (m.support : Set ι) ∈ F}) :
    faceSupportedSubmoduleEquivFinsupp R F g m = g.val.coeff m.val := (rfl)

/-- The inverse of `faceSupportedSubmoduleEquivFinsupp R F` maps `Finsupp.single m r` to
`monomial m.1 r`. -/
@[simp] theorem coe_faceSupportedSubmoduleEquivFinsupp_symm_single (F : LowerSet (Set ι))
    (m : {m : ι →₀ ℕ // (m.support : Set ι) ∈ F}) (r : R) :
    ((faceSupportedSubmoduleEquivFinsupp R F).symm (Finsupp.single m r) : MvPolynomial ι R) =
      monomial m.val r := by
  ext d
  change (((Finsupp.supportedEquivFinsupp (R := R) {m : ι →₀ ℕ | (m.support : Set ι) ∈ F}).symm
    (Finsupp.single m r)).val d) = (monomial m.val r).coeff d
  rw [Finsupp.supportedEquivFinsupp_symm_single]; rfl

/-- Standard monomial `R`-basis of `StanleyReisnerRing R F`, indexed by `{m // ↑m.support ∈ F}`. -/
noncomputable def stanleyReisnerMonomialBasis (F : LowerSet (Set ι)) :
    Module.Basis {m : ι →₀ ℕ // (m.support : Set ι) ∈ F} R (StanleyReisnerRing R F) :=
  Module.Basis.ofRepr <|
    (stanleyReisnerLinearEquiv R F).trans (faceSupportedSubmoduleEquivFinsupp R F)

/-- Definitional formula for `stanleyReisnerMonomialBasis R F`. -/
lemma stanleyReisnerMonomialBasis_def (F : LowerSet (Set ι)) :
    stanleyReisnerMonomialBasis R F =
      Module.Basis.ofRepr
        ((stanleyReisnerLinearEquiv R F).trans (faceSupportedSubmoduleEquivFinsupp R F)) := (rfl)

/-- The `m`-th basis element of `stanleyReisnerMonomialBasis R F` is the coset of `monomial m.1 1`.
-/
@[simp, grind =] theorem stanleyReisnerMonomialBasis_apply (F : LowerSet (Set ι))
    (m : {m : ι →₀ ℕ // (m.support : Set ι) ∈ F}) :
    stanleyReisnerMonomialBasis R F m = stanleyReisnerMk R F (monomial m.val 1) := by
  change (stanleyReisnerLinearEquiv R F).symm
    ((faceSupportedSubmoduleEquivFinsupp R F).symm (Finsupp.single m 1)) =
    stanleyReisnerMk R F (monomial m.val 1)
  rw [stanleyReisnerLinearEquiv_symm_apply, coe_faceSupportedSubmoduleEquivFinsupp_symm_single]

/-- Coordinates of `stanleyReisnerMk R F f` in `stanleyReisnerMonomialBasis R F` are `f.coeff m.1`.
-/
@[simp, grind =] theorem stanleyReisnerMonomialBasis_repr_mk_apply (F : LowerSet (Set ι))
    (f : MvPolynomial ι R) (m : {m : ι →₀ ℕ // (m.support : Set ι) ∈ F}) :
    (stanleyReisnerMonomialBasis R F).repr (stanleyReisnerMk R F f) m = f.coeff m.val := by
  change faceSupportedSubmoduleEquivFinsupp R F
    (stanleyReisnerLinearEquiv R F (stanleyReisnerMk R F f)) m = f.coeff m.val
  rw [faceSupportedSubmoduleEquivFinsupp_apply, coe_stanleyReisnerLinearEquiv_mk,
    coeff_faceTruncate_of_mem R f m.property]
end Ring
end SupportedAndBasis

section Witnesses
private lemma coordVarIdeal_singleton_zero_ne_bot (R : Type*) [CommSemiring R] [Nontrivial R] :
    coordVarIdeal R ({0} : Set (Fin 2)) ≠ ⊥ := by
  intro hbot
  have hmem : (X 0 : MvPolynomial (Fin 2) R) ∈ coordVarIdeal R ({0} : Set (Fin 2)) :=
    Ideal.subset_span ⟨0, Set.mem_singleton 0, rfl⟩
  rw [hbot, Ideal.mem_bot] at hmem
  have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 0 1)) hmem
  simp [coeff_X] at hc

private lemma coordVarIdeal_singleton_zero_ne_top (R : Type*) [CommSemiring R] [Nontrivial R] :
    coordVarIdeal R ({0} : Set (Fin 2)) ≠ ⊤ := by
  classical
  intro htop
  have h1 : (1 : MvPolynomial (Fin 2) R) ∈ coordVarIdeal R ({0} : Set (Fin 2)) :=
    htop.symm ▸ Submodule.mem_top
  obtain ⟨i, _, hi⟩ := (mem_coordVarIdeal_iff R).mp h1 0
    (by rw [one_def, support_monomial, ite_eq_right one_ne_zero]; simp)
  exact hi rfl

/-- Over `[CommRing R] [Nontrivial R]`, `Ideal.span {X 0 - X 1}` is not a monomial ideal. -/
theorem not_isMonomialIdeal_span_X_sub_X (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsMonomialIdeal
      (Ideal.span ({X (0 : Fin 2) - X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) R))) := by
  classical
  intro hmon
  have hne01 : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single 1 1 := by
    intro heq; have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq; simp at h0
  have hm0 : Finsupp.single (0 : Fin 2) 1 ∈ (X 0 - X 1 : MvPolynomial (Fin 2) R).support := by
    rw [mem_support_iff, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_X, coeff_X,
      ite_eq_left rfl, ite_eq_right hne01, sub_zero]
    exact one_ne_zero
  have hX0_mem : (X 0 : MvPolynomial (Fin 2) R) ∈
      Ideal.span ({X 0 - X 1} : Set (MvPolynomial (Fin 2) R)) :=
    isMonomialIdeal_iff.mp hmon (Ideal.subset_span (Set.mem_singleton _)) _ hm0
  let φ : MvPolynomial (Fin 2) R →ₐ[R] R := aeval (fun _ : Fin 2 ↦ (1 : R))
  have hspan_le :
      Ideal.span ({X 0 - X 1} : Set (MvPolynomial (Fin 2) R)) ≤ RingHom.ker φ.toRingHom := by
    rw [Ideal.span_le]; rintro p hp; rw [Set.mem_singleton_iff.mp hp]
    change φ (X 0 - X 1) = 0; simp [φ]
  have heval : φ (X 0) = 0 := hspan_le hX0_mem; simp [φ] at heval

/-- Positive witness: there exists a nonzero proper monomial ideal of `MvPolynomial (Fin 2) R`. -/
theorem exists_isMonomialIdeal (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ I : Ideal (MvPolynomial (Fin 2) R), IsMonomialIdeal I ∧ I ≠ ⊥ ∧ I ≠ ⊤ :=
  ⟨coordVarIdeal R ({0} : Set (Fin 2)), isMonomialIdeal_coordVarIdeal R _,
    coordVarIdeal_singleton_zero_ne_bot R, coordVarIdeal_singleton_zero_ne_top R⟩

/-- Negative witness: over `[CommRing R] [Nontrivial R]`, there exists a non-monomial ideal. -/
theorem exists_not_isMonomialIdeal (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ I : Ideal (MvPolynomial (Fin 2) R), ¬ IsMonomialIdeal I :=
  ⟨Ideal.span {X 0 - X 1}, not_isMonomialIdeal_span_X_sub_X R⟩

/-- Over `[CommSemiring R]`, `Ideal.span {X 0 ^ 2}` in `MvPolynomial (Fin 2) R` is monomial. -/
theorem isMonomialIdeal_span_X_sq (R : Type*) [CommSemiring R] :
    IsMonomialIdeal (Ideal.span ({(X 0 : MvPolynomial (Fin 2) R) ^ 2} :
      Set (MvPolynomial (Fin 2) R))) := by
  rw [X_pow_eq_monomial, ← Set.image_singleton (f := fun m : Fin 2 →₀ ℕ ↦ monomial m (1 : R))]
  exact isMonomialIdeal_span_monomial_image _

/-- Over `[CommSemiring R] [Nontrivial R]`, `Ideal.span {X 0 ^ 2}` is not squarefree monomial. -/
theorem not_isSquarefreeMonomialIdeal_span_X_sq (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ IsSquarefreeMonomialIdeal (Ideal.span ({(X 0 : MvPolynomial (Fin 2) R) ^ 2} :
      Set (MvPolynomial (Fin 2) R))) := by
  classical
  intro hsq; set I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span {X 0 ^ 2}
  have hIeq := isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hsq
  have hX0_notMem : (X 0 : MvPolynomial (Fin 2) R) ∉ I := by
    intro hmem
    have hm : I = Ideal.span ((fun m : Fin 2 →₀ ℕ ↦ monomial m (1 : R)) ''
        {Finsupp.single 0 2}) := by simp [I, X_pow_eq_monomial]
    rw [hm, mem_ideal_span_monomial_image] at hmem
    obtain ⟨s, hs, hle⟩ := hmem (Finsupp.single 0 1)
      (by rw [X, support_monomial, ite_eq_right one_ne_zero]; simp)
    rw [Set.mem_singleton_iff] at hs; subst hs; have h0 := hle 0; simp at h0
  have hsing_mem : (({0} : Finset (Fin 2)) : Set (Fin 2)) ∈ stanleyReisnerComplex I := by
    rw [coe_mem_stanleyReisnerComplex_iff, squarefreeMonomial_singleton]; exact hX0_notMem
  have hsq_mem : (X 0 : MvPolynomial (Fin 2) R) ^ 2 ∈
      stanleyReisnerIdeal R (stanleyReisnerComplex I) :=
    hIeq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hsupp_sq : Finsupp.single (0 : Fin 2) 2 ∈ ((X 0 : MvPolynomial (Fin 2) R) ^ 2).support := by
    rw [X_pow_eq_monomial, support_monomial, ite_eq_right one_ne_zero]; simp
  have hnot_supp := (mem_stanleyReisnerIdeal_iff R).mp hsq_mem _ hsupp_sq
  rw [Finsupp.support_single 0 (by decide : (2 : ℕ) ≠ 0)] at hnot_supp
  exact hnot_supp hsing_mem

/-- Positive witness: there exists a nonzero proper squarefree monomial ideal on `Fin 2`. -/
theorem exists_isSquarefreeMonomialIdeal (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ I : Ideal (MvPolynomial (Fin 2) R), IsSquarefreeMonomialIdeal I ∧ I ≠ ⊥ ∧ I ≠ ⊤ :=
  ⟨coordVarIdeal R ({0} : Set (Fin 2)), isSquarefreeMonomialIdeal_coordVarIdeal R _,
    coordVarIdeal_singleton_zero_ne_bot R, coordVarIdeal_singleton_zero_ne_top R⟩

/-- Negative witness: over `[Nontrivial R]`, there exists a non-squarefree monomial ideal. -/
theorem exists_not_isSquarefreeMonomialIdeal (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ I : Ideal (MvPolynomial (Fin 2) R), IsMonomialIdeal I ∧ ¬ IsSquarefreeMonomialIdeal I :=
  ⟨Ideal.span {X 0 ^ 2}, isMonomialIdeal_span_X_sq R, not_isSquarefreeMonomialIdeal_span_X_sq R⟩
end Witnesses
end MvPolynomial
end
