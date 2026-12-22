module

public import PaperLib.AlgebraicGeometry.Berkovich.Spectrum
public import PaperLib.AlgebraicGeometry.Tropical.AffineToric

import Mathlib.Algebra.AffineMonoid.Embedding

/-!
# Payne's Berkovich–Tropical Analytification Bridge and Affine Toric Skeletons

Building on `PaperLib.AlgebraicGeometry.Berkovich.Spectrum` and
`PaperLib.AlgebraicGeometry.Tropical.AffineToric`, this module formalizes the affine and
projective-limit components of Payne's Berkovich–tropical analytification bridge across
commutative rings and monoid algebras:

1. **Pre-logarithmic coordinate tropicalization, Kato support compatibility, and monomial Gauss
   functions**: `BerkovichSeminorm.coordTrop`, `BerkovichSeminorm.monoidAlgTrop`, contravariant
   functoriality, compatibility with `TauCeti.Toric.AffineExtendedTrop.katoSupport` and
   `BerkovichSeminorm.supp`, and `BerkovichSeminorm.monomialGaussFun`.
2. **Linearly orderable monoids, dual semigroups, and torsion counterexample**:
   `AddCommMonoid.IsLinearlyOrderable` across `Fin d → ℤ`, `Fin r → ℕ`, additive submonoids,
   finitely generated cancellative root-cancellative monoids, and
   `TauCeti.Toric.dualSemigroup hi σ`, together with the torsion failure of multiplicativity on
   `AddMonoidAlgebra ℂ (ZMod 2)`.
3. **Payne's Gauss skeleton section and projective limit comparison**:
   `BerkovichSeminorm.gaussSkeleton`, `BerkovichSeminorm.universalLog`,
   `BerkovichSeminorm.freeCoordTropLimit`, `BerkovichSeminorm.FreeCoordTropLimit`,
   `BerkovichSeminorm.toFreeCoordTropLimit`, and `BerkovichSpectrum.toFreeCoordTropLimit` with
   closed-embedding and compactness theorems.

Global gluing across finite toric fans and Kato stratum comparisons are developed in
`PaperLib.AlgebraicGeometry.Tropical.BerkovichFan`.

## Main declarations

- `BerkovichSeminorm.coordTrop`, `BerkovichSeminorm.monoidAlgTrop`,
  `BerkovichSeminorm.monomialGaussFun`: pre-logarithmic coordinate tropicalization, monoid-algebra
  tropicalization, and monomial Gauss function.
- `AddCommMonoid.IsLinearlyOrderable`, `TauCeti.Toric.instIsLinearlyOrderableDualSemigroup`,
  `AddCommMonoid.not_isLinearlyOrderable_zmod_two`,
  `BerkovichSeminorm.not_isBerkovichSeminorm_monomialGaussFun_zmod_two`: linearly orderable
  additive monoids, dual-semigroup orderability, and torsion sharpness witnesses.
- `BerkovichSeminorm.gaussSkeleton`, `BerkovichSeminorm.isClosedEmbedding_gaussSkeleton`,
  `BerkovichSeminorm.universalLog`, `BerkovichSeminorm.isClosedEmbedding_universalLog`,
  `BerkovichSeminorm.FreeCoordHom`, `BerkovichSeminorm.freeCoordTropLimit`,
  `BerkovichSeminorm.FreeCoordTropLimit`, `BerkovichSeminorm.toFreeCoordTropLimit`,
  `BerkovichSeminorm.isClosedEmbedding_toFreeCoordTropLimit`,
  `BerkovichSpectrum.toFreeCoordTropLimit`,
  `BerkovichSpectrum.isClosedEmbedding_toFreeCoordTropLimit`,
  `BerkovichSpectrum.isCompact_range_toFreeCoordTropLimit`: Payne's Gauss skeleton section and
  projective-limit closed embeddings.

## References

* Alex Abreu, Marco Pacini, Matheus Secco, *On moduli spaces of roots in algebraic and tropical
  geometry*, arXiv:2204.13471 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

open Filter Multiplicative Set Topology
open scoped NNReal TauCeti.Toric

/-! ### 1. Pre-Logarithmic Coordinate Tropicalization and Monomial Gauss Function -/

namespace BerkovichSeminorm
section CoordTrop

variable {R A B S T : Type*} [CommRing R] [CommRing A] [CommRing B]
  [AddCommMonoid S] [AddCommMonoid T]

/-- Pulling back a Berkovich seminorm along `φ : A →+* B` commutes with `.toNNReal`. -/
@[simp, grind =] theorem toNNReal_comap (φ : A →+* B) (w : BerkovichSeminorm B) (a : A) :
    (w.comap φ).toNNReal a = w.toNNReal (φ a) := by
  ext; rfl

/-- Continuous evaluation `v ↦ v.toNNReal a` on `BerkovichSeminorm A`. -/
@[fun_prop] theorem continuous_toNNReal_eval (a : A) :
    Continuous (fun v : BerkovichSeminorm A ↦ v.toNNReal a) :=
  Continuous.nonnegMk (continuous_eval a) fun v ↦ v.apply_nonneg a

/-- Coordinate tropicalization `trop_α : C(BerkovichSeminorm A, AffineExtendedTrop S)` attached to
a pre-logarithmic coordinate homomorphism `α : Multiplicative S →* A`. -/
noncomputable def coordTrop (α : Multiplicative S →* A) :
    C(BerkovichSeminorm A, TauCeti.Toric.AffineExtendedTrop S) where
  toFun v := ⟨{ toFun := fun s ↦ WithTop.negLog (v.toNNReal (α (ofAdd s)))
                map_zero' := by rw [ofAdd_zero, map_one, toNNReal_one, WithTop.negLog_one]
                map_add' := fun s t ↦ by
                  rw [ofAdd_add, map_mul, toNNReal_mul, WithTop.negLog_mul] }⟩
  continuous_toFun := TauCeti.Toric.AffineExtendedTrop.continuous_iff.mpr fun s ↦
    WithTop.continuous_negLog.comp (continuous_toNNReal_eval (α (ofAdd s)))

/-- Definitional unfolding of `BerkovichSeminorm.coordTrop`. -/
theorem coordTrop_def (α : Multiplicative S →* A) (v : BerkovichSeminorm A) :
    coordTrop α v = ⟨{ toFun := fun s ↦ WithTop.negLog (v.toNNReal (α (ofAdd s)))
                       map_zero' := by rw [ofAdd_zero, map_one, toNNReal_one, WithTop.negLog_one]
                       map_add' := fun s t ↦ by
                         rw [ofAdd_add, map_mul, toNNReal_mul, WithTop.negLog_mul] }⟩ := rfl

/-- Evaluation of `coordTrop α v` at `s : S` equals `-log (v (α (ofAdd s)))`. -/
@[simp, grind =] theorem coordTrop_apply (α : Multiplicative S →* A) (v : BerkovichSeminorm A)
    (s : S) : coordTrop α v s = WithTop.negLog (v.toNNReal (α (ofAdd s))) := rfl

/-- Evaluating `coordTrop α v` at `s` yields `⊤` whenever `v (α (ofAdd s)) = 0`. -/
theorem coordTrop_apply_of_eq_zero {α : Multiplicative S →* A} {v : BerkovichSeminorm A} {s : S}
    (h : v (α (ofAdd s)) = 0) : coordTrop α v s = ⊤ := by
  have h0 : v.toNNReal (α (ofAdd s)) = 0 := by ext; simpa using h
  rw [coordTrop_apply, h0, WithTop.negLog_zero]

/-- Evaluating `coordTrop α v` at `s` yields `-Real.log (v (α (ofAdd s)))` whenever
`0 < v (α (ofAdd s))`. -/
theorem coordTrop_apply_of_pos {α : Multiplicative S →* A} {v : BerkovichSeminorm A} {s : S}
    (h : 0 < v (α (ofAdd s))) :
    coordTrop α v s = ((-Real.log (v (α (ofAdd s))) : ℝ) : WithTop ℝ) := by
  have hne : v.toNNReal (α (ofAdd s)) ≠ 0 :=
    fun h0 ↦ h.ne' (by simpa using congrArg (fun u : ℝ≥0 ↦ (u : ℝ)) h0)
  rw [coordTrop_apply, WithTop.negLog_of_ne_zero hne, coe_toNNReal]

/-- Negative exponential of `coordTrop α v s` recovers `v.toNNReal (α (ofAdd s))`. -/
@[grind =] theorem expNeg_coordTrop_apply (α : Multiplicative S →* A)
    (v : BerkovichSeminorm A) (s : S) :
    WithTop.expNeg (coordTrop α v s) = v.toNNReal (α (ofAdd s)) := by
  rw [coordTrop_apply, WithTop.expNeg_negLog]

/-- Compatibility of `coordTrop` with `AffineExtendedTrop.katoSupport` and `v.supp`. -/
@[grind =] theorem mem_katoSupport_coordTrop_iff (α : Multiplicative S →* A)
    (v : BerkovichSeminorm A) (m : Multiplicative S) :
    m ∈ TauCeti.Toric.AffineExtendedTrop.katoSupport (coordTrop α v) ↔ α m ∈ v.supp := by
  rw [TauCeti.Toric.AffineExtendedTrop.mem_katoSupport_iff, coordTrop_apply, ofAdd_toAdd,
    WithTop.negLog_eq_top_iff, mem_supp_iff, ← NNReal.coe_inj, coe_toNNReal, NNReal.coe_zero]

/-- Set-level Kato support preimage identity `katoSupport (coordTrop α v) = α ⁻¹' v.supp`. -/
theorem coe_katoSupport_coordTrop (α : Multiplicative S →* A) (v : BerkovichSeminorm A) :
    (TauCeti.Toric.AffineExtendedTrop.katoSupport (coordTrop α v) : Set (Multiplicative S)) =
      α ⁻¹' (v.supp : Set A) := Set.ext (mem_katoSupport_coordTrop_iff α v)

/-- Contravariant naturality of coordinate tropicalization: `g^trop (trop_β w) = trop_α (w.comap φ)`
whenever `β ∘ g = φ ∘ α`. -/
theorem comap_coordTrop {α : Multiplicative S →* A} {β : Multiplicative T →* B} {φ : A →+* B}
    {g : S →+ T} (hcomm : ∀ s : S, β (ofAdd (g s)) = φ (α (ofAdd s))) (w : BerkovichSeminorm B) :
    TauCeti.Toric.AffineExtendedTrop.comap g (coordTrop β w) = coordTrop α (w.comap φ) := by
  ext s
  simp [hcomm s]

variable (R S) in
/-- Monoid-algebra tropicalization `trop_{R, S} : C(M_Berk(R[S]), AffineExtendedTrop S)`. -/
noncomputable def monoidAlgTrop :
    C(BerkovichSeminorm (AddMonoidAlgebra R S), TauCeti.Toric.AffineExtendedTrop S) :=
  coordTrop (AddMonoidAlgebra.of R S)

/-- Definitional unfolding of `BerkovichSeminorm.monoidAlgTrop`. -/
theorem monoidAlgTrop_def : monoidAlgTrop R S = coordTrop (AddMonoidAlgebra.of R S) := rfl

/-- Evaluation of `monoidAlgTrop R S v` at `s : S` equals `-log (v (single s 1))`. -/
@[simp, grind =] theorem monoidAlgTrop_apply (v : BerkovichSeminorm (AddMonoidAlgebra R S))
    (s : S) : monoidAlgTrop R S v s = WithTop.negLog (v.toNNReal (AddMonoidAlgebra.single s 1)) :=
  rfl

/-- Evaluating `monoidAlgTrop R S v` at `s` yields `⊤` whenever `v (single s 1) = 0`. -/
theorem monoidAlgTrop_apply_of_eq_zero {v : BerkovichSeminorm (AddMonoidAlgebra R S)} {s : S}
    (h : v (AddMonoidAlgebra.single s 1) = 0) : monoidAlgTrop R S v s = ⊤ :=
  coordTrop_apply_of_eq_zero h

/-- Evaluating `monoidAlgTrop R S v` at `s` yields `-Real.log (v (single s 1))` whenever
`0 < v (single s 1)`. -/
theorem monoidAlgTrop_apply_of_pos {v : BerkovichSeminorm (AddMonoidAlgebra R S)} {s : S}
    (h : 0 < v (AddMonoidAlgebra.single s 1)) :
    monoidAlgTrop R S v s = ((-Real.log (v (AddMonoidAlgebra.single s 1)) : ℝ) : WithTop ℝ) :=
  coordTrop_apply_of_pos h

/-- Negative exponential of `monoidAlgTrop R S v s` recovers `v.toNNReal (single s 1)`. -/
@[grind =] theorem expNeg_monoidAlgTrop_apply
    (v : BerkovichSeminorm (AddMonoidAlgebra R S)) (s : S) :
    WithTop.expNeg (monoidAlgTrop R S v s) = v.toNNReal (AddMonoidAlgebra.single s 1) :=
  expNeg_coordTrop_apply (AddMonoidAlgebra.of R S) v s

/-- Naturality of `monoidAlgTrop` with respect to `AddMonoidAlgebra.mapDomainRingHom`. -/
@[simp, grind =] theorem comap_monoidAlgTrop (g : S →+ T)
    (w : BerkovichSeminorm (AddMonoidAlgebra R T)) :
    TauCeti.Toric.AffineExtendedTrop.comap g (monoidAlgTrop R T w) =
      monoidAlgTrop R S (w.comap (AddMonoidAlgebra.mapDomainRingHom R g)) :=
  comap_coordTrop (fun s ↦ by simp [AddMonoidAlgebra.of_apply]) w

/-- The monomial Gauss function `σ_{v₀}(x) : AddMonoidAlgebra R S → ℝ`, sending `f` to
`max_{s ∈ f.coeff.support} v₀(f_s) e^{-x(s)}` (and `0` when `f = 0`). -/
noncomputable def monomialGaussFun (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) (f : AddMonoidAlgebra R S) : ℝ :=
  (((f.coeff.support.sup fun s ↦ v₀.toNNReal (f.coeff s) * WithTop.expNeg (x s)) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `BerkovichSeminorm.monomialGaussFun`. -/
theorem monomialGaussFun_def (v₀ : BerkovichSeminorm R) (x : TauCeti.Toric.AffineExtendedTrop S)
    (f : AddMonoidAlgebra R S) : monomialGaussFun v₀ x f =
      (((f.coeff.support.sup fun s ↦ v₀.toNNReal (f.coeff s) * WithTop.expNeg (x s)) : ℝ≥0) : ℝ) :=
  rfl

/-- Every monomial Gauss value `monomialGaussFun v₀ x f` is nonnegative. -/
theorem monomialGaussFun_nonneg (v₀ : BerkovichSeminorm R) (x : TauCeti.Toric.AffineExtendedTrop S)
    (f : AddMonoidAlgebra R S) : 0 ≤ monomialGaussFun v₀ x f := NNReal.coe_nonneg _

/-- Upper-bound equivalence `monomialGaussFun v₀ x f ≤ M` for `0 ≤ M` in terms of all terms on
`f.coeff.support`. -/
@[grind =] theorem monomialGaussFun_le_iff (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) (f : AddMonoidAlgebra R S) {M : ℝ} (hM : 0 ≤ M) :
    monomialGaussFun v₀ x f ≤ M ↔
      ∀ s ∈ f.coeff.support, v₀ (f.coeff s) * (WithTop.expNeg (x s) : ℝ) ≤ M := by
  let Mnn : ℝ≥0 := ⟨M, hM⟩
  have hMnn : (Mnn : ℝ) = M := rfl
  rw [← hMnn, monomialGaussFun_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact forall₂_congr fun s _ ↦ by rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_toNNReal]

/-- Each monomial term `v₀ (f.coeff s) * expNeg (x s)` is bounded above by
`monomialGaussFun v₀ x f`. -/
theorem term_le_monomialGaussFun (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) (f : AddMonoidAlgebra R S) (s : S) :
    v₀ (f.coeff s) * (WithTop.expNeg (x s) : ℝ) ≤ monomialGaussFun v₀ x f := by
  by_cases hs : s ∈ f.coeff.support
  · exact (monomialGaussFun_le_iff v₀ x f (monomialGaussFun_nonneg v₀ x f)).mp le_rfl s hs
  · rw [Finsupp.notMem_support_iff.mp hs, map_zero, zero_mul]; exact monomialGaussFun_nonneg v₀ x f

/-- `monomialGaussFun v₀ x` vanishes at `0`. -/
@[simp, grind =] theorem monomialGaussFun_zero (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) : monomialGaussFun v₀ x 0 = 0 := by
  rw [monomialGaussFun_def]; simp

/-- Value of `monomialGaussFun v₀ x` on a single monomial `AddMonoidAlgebra.single s c`. -/
@[simp, grind =] theorem monomialGaussFun_single (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) (s : S) (c : R) :
    monomialGaussFun v₀ x (AddMonoidAlgebra.single s c) = v₀ c * (WithTop.expNeg (x s) : ℝ) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · refine le_antisymm ((monomialGaussFun_le_iff v₀ x (AddMonoidAlgebra.single s c)
        (mul_nonneg (v₀.apply_nonneg c) (WithTop.expNeg (x s)).val_nonneg)).mpr fun t ht ↦ ?_)
      (by simpa using term_le_monomialGaussFun v₀ x (AddMonoidAlgebra.single s c) s)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.mem_support_single] at ht; rcases ht with ⟨rfl, _⟩
    simp

/-- `monomialGaussFun v₀ x` takes the value `1` at `1`. -/
@[simp, grind =] theorem monomialGaussFun_one (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) : monomialGaussFun v₀ x 1 = 1 := by
  rw [AddMonoidAlgebra.one_def, monomialGaussFun_single, map_one, map_zero, WithTop.expNeg_zero,
    NNReal.coe_one, mul_one]

/-- `monomialGaussFun v₀ x` is invariant under negation. -/
@[simp, grind =] theorem monomialGaussFun_neg (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) (f : AddMonoidAlgebra R S) :
    monomialGaussFun v₀ x (-f) = monomialGaussFun v₀ x f := by
  exact le_antisymm
    ((monomialGaussFun_le_iff v₀ x _ (monomialGaussFun_nonneg v₀ x f)).mpr fun s _ ↦ by
      simpa [v₀.map_neg] using term_le_monomialGaussFun v₀ x f s)
    ((monomialGaussFun_le_iff v₀ x _ (monomialGaussFun_nonneg v₀ x (-f))).mpr fun s _ ↦ by
      simpa [v₀.map_neg] using term_le_monomialGaussFun v₀ x (-f) s)

/-- Ultrametric inequality for `monomialGaussFun`. -/
theorem monomialGaussFun_add_le_max (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) (f g : AddMonoidAlgebra R S) :
    monomialGaussFun v₀ x (f + g) ≤ max (monomialGaussFun v₀ x f) (monomialGaussFun v₀ x g) := by
  rw [monomialGaussFun_le_iff v₀ x _ (le_max_of_le_left (monomialGaussFun_nonneg v₀ x f))]
  intro s _; rw [AddMonoidAlgebra.coeff_add]
  calc v₀ (f.coeff s + g.coeff s) * (WithTop.expNeg (x s) : ℝ)
      ≤ max (v₀ (f.coeff s)) (v₀ (g.coeff s)) * (WithTop.expNeg (x s) : ℝ) :=
        mul_le_mul_of_nonneg_right (v₀.map_add_le_max _ _) (WithTop.expNeg (x s)).val_nonneg
    _ = max (v₀ (f.coeff s) * _) (v₀ (g.coeff s) * _) :=
        max_mul_of_nonneg _ _ (WithTop.expNeg (x s)).val_nonneg
    _ ≤ max (monomialGaussFun v₀ x f) (monomialGaussFun v₀ x g) :=
        max_le_max (term_le_monomialGaussFun v₀ x f s) (term_le_monomialGaussFun v₀ x g s)

/-- Submultiplicativity of `monomialGaussFun` over an arbitrary additive commutative monoid `S`. -/
theorem monomialGaussFun_mul_le (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) (f g : AddMonoidAlgebra R S) :
    monomialGaussFun v₀ x (f * g) ≤ monomialGaussFun v₀ x f * monomialGaussFun v₀ x g := by
  classical
  rw [monomialGaussFun_le_iff v₀ x _
    (mul_nonneg (monomialGaussFun_nonneg v₀ x f) (monomialGaussFun_nonneg v₀ x g))]
  intro u _
  have hsum : (f * g).coeff u =
      ∑ p ∈ (f.coeff.support ×ˢ g.coeff.support).filter (fun p ↦ p.1 + p.2 = u),
        f.coeff p.1 * g.coeff p.2 := by
    rw [AddMonoidAlgebra.coeff_mul]; simp only [Finsupp.sum, Finset.sum_filter, Finset.sum_product]
  rw [hsum]
  have hfin : ∀ T : Finset (S × S), (∀ p ∈ T, p.1 + p.2 = u) →
      v₀ (∑ p ∈ T, f.coeff p.1 * g.coeff p.2) * (WithTop.expNeg (x u) : ℝ) ≤
        monomialGaussFun v₀ x f * monomialGaussFun v₀ x g := fun T ↦ by
    induction T using Finset.induction_on with
    | empty =>
      intro _; simp only [Finset.sum_empty, map_zero, zero_mul]
      exact mul_nonneg (monomialGaussFun_nonneg v₀ x f) (monomialGaussFun_nonneg v₀ x g)
    | @insert p T hp ih =>
      intro hT; rw [Finset.sum_insert hp]
      have hterm : v₀ (f.coeff p.1 * g.coeff p.2) * (WithTop.expNeg (x u) : ℝ) ≤
          monomialGaussFun v₀ x f * monomialGaussFun v₀ x g := by
        rw [map_mul, ← hT p (Finset.mem_insert_self p T), map_add x, WithTop.expNeg_add,
          NNReal.coe_mul, mul_mul_mul_comm]
        exact mul_le_mul (term_le_monomialGaussFun v₀ x f p.1)
          (term_le_monomialGaussFun v₀ x g p.2)
          (mul_nonneg (v₀.apply_nonneg _) (WithTop.expNeg (x p.2)).val_nonneg)
          (monomialGaussFun_nonneg v₀ x f)
      exact ((mul_le_mul_of_nonneg_right (v₀.map_add_le_max _ _) (WithTop.expNeg
          (x u)).val_nonneg).trans_eq
        (max_mul_of_nonneg _ _ (WithTop.expNeg (x u)).val_nonneg)).trans
        (max_le hterm (ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)))
  exact hfin _ fun _ hp ↦ (Finset.mem_filter.mp hp).2

end CoordTrop
end BerkovichSeminorm

/-! ### 2. Linearly Orderable Monoids, Dual Semigroups, and Torsion Counterexample -/

namespace AddCommMonoid
section Orderable

/-- An additive commutative monoid `S` is *linearly orderable* if it embeds via an injective
additive monoid homomorphism into a linearly ordered cancellative additive commutative monoid
`(Λ, +, 0, ≤)` in the same universe. -/
class IsLinearlyOrderable (S : Type u) [AddCommMonoid S] : Prop where
  /-- Existence of an injective homomorphism into a linearly ordered cancellative monoid. -/
  exists_injective :
    ∃ (Λ : Type u) (_ : AddCommMonoid Λ) (_ : LinearOrder Λ) (_ : IsOrderedCancelAddMonoid Λ)
      (ι : S →+ Λ), Function.Injective ι

/-- Equivalence characterizing `AddCommMonoid.IsLinearlyOrderable S` via existence of an injective
additive homomorphism into a linearly ordered cancellative additive monoid. -/
@[grind =] theorem isLinearlyOrderable_iff (S : Type u) [AddCommMonoid S] :
    IsLinearlyOrderable S ↔
      ∃ (Λ : Type u) (_ : AddCommMonoid Λ) (_ : LinearOrder Λ) (_ : IsOrderedCancelAddMonoid Λ)
        (ι : S →+ Λ), Function.Injective ι :=
  ⟨fun h ↦ h.exists_injective, fun h ↦ ⟨h⟩⟩

/-- Any linearly ordered cancellative additive commutative monoid is linearly orderable. -/
instance instIsLinearlyOrderableOfLinearOrder (Λ : Type u) [AddCommMonoid Λ] [LinearOrder Λ]
    [IsOrderedCancelAddMonoid Λ] : IsLinearlyOrderable Λ :=
  ⟨Λ, inferInstance, inferInstance, inferInstance, AddMonoidHom.id Λ, Function.injective_id⟩

/-- Linear orderability pulls back along injective additive monoid homomorphisms. -/
theorem IsLinearlyOrderable.of_injective {S T : Type u} [AddCommMonoid S] [AddCommMonoid T]
    [IsLinearlyOrderable T] (f : S →+ T) (hf : Function.Injective f) :
    IsLinearlyOrderable S := by
  obtain ⟨Λ, hM, hL, hO, ι, hι⟩ := IsLinearlyOrderable.exists_injective (S := T)
  exact ⟨⟨Λ, hM, hL, hO, ι.comp f, hι.comp hf⟩⟩

private instance instIsOrderedCancelAddMonoidULiftLexPiInt (d : ℕ) :
    IsOrderedCancelAddMonoid (ULift.{u} (Lex (Fin d → ℤ))) where
  add_le_add_left a b hab c := IsOrderedAddMonoid.add_le_add_left a.down b.down hab c.down
  le_of_add_le_add_left a b c h :=
    IsOrderedCancelAddMonoid.le_of_add_le_add_left a.down b.down c.down h

/-- Every integer coordinate lattice `Fin d → ℤ` is linearly orderable via `Lex (Fin d → ℤ)`. -/
instance instIsLinearlyOrderablePiInt (d : ℕ) : IsLinearlyOrderable (Fin d → ℤ) :=
  ⟨Lex (Fin d → ℤ), inferInstance, inferInstance, inferInstance,
    { toFun := toLex, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }, toLex.injective⟩

/-- Every free additive monoid `Fin r → ℕ` is linearly orderable via `Fin r → ℤ`. -/
instance instIsLinearlyOrderablePiNat (r : ℕ) : IsLinearlyOrderable (Fin r → ℕ) :=
  IsLinearlyOrderable.of_injective
    { toFun := fun c j ↦ (c j : ℤ), map_zero' := rfl,
      map_add' := fun c d ↦ funext fun j ↦ Nat.cast_add (c j) (d j) }
    fun _ _ hcd ↦ funext fun j ↦ Nat.cast_injective (congrFun hcd j)

/-- Every additive submonoid of a linearly orderable additive commutative monoid is linearly
orderable. -/
instance instIsLinearlyOrderableAddSubmonoid {M : Type u} [AddCommMonoid M]
    [IsLinearlyOrderable M] (P : AddSubmonoid M) : IsLinearlyOrderable P :=
  IsLinearlyOrderable.of_injective P.subtype Subtype.val_injective

/-- Every finitely generated cancellative root-cancellative (`HasUniqueDiv`) additive commutative
monoid is linearly orderable via its Grothendieck lattice embedding. -/
noncomputable instance instIsLinearlyOrderableOfFG (S : Type u) [AddCancelCommMonoid S]
    [AddMonoid.FG S] [HasUniqueDiv S] : IsLinearlyOrderable S := by
  let d := AffineAddMonoid.dim S
  let emb : S →+ ULift.{u} (Lex (Fin d → ℤ)) :=
    { toFun := fun s ↦ ULift.up (toLex fun j ↦
        FreeAddCommGroup.equivFinsupp (Fin d) (AffineAddMonoid.embedding S s) j)
      map_zero' := by apply congrArg ULift.up; apply congrArg toLex; ext; simp
      map_add' := fun s t ↦ by apply congrArg ULift.up; apply congrArg toLex; ext; simp }
  refine ⟨⟨ULift.{u} (Lex (Fin d → ℤ)), inferInstance, inferInstance, inferInstance, emb,
    fun s t hst ↦ AffineAddMonoid.embedding_injective <|
      (FreeAddCommGroup.equivFinsupp (Fin d)).injective <|
        Finsupp.ext fun j ↦ congrFun (ofLex.congr_arg (congrArg ULift.down hst)) j⟩⟩

/-- Variant of `instIsLinearlyOrderableOfFG` phrased with explicit root-cancellativity
`∀ k > 0, k • a = k • b → a = b`. -/
theorem isLinearlyOrderable_of_rootCancel (S : Type u) [AddCancelCommMonoid S] [AddMonoid.FG S]
    (hroot : ∀ {k : ℕ}, 0 < k → ∀ {a b : S}, k • a = k • b → a = b) :
    IsLinearlyOrderable S := by
  have : HasUniqueDiv S := ⟨fun k hk _ _ hab ↦ hroot (Nat.pos_of_ne_zero hk) hab⟩
  infer_instance

/-- Every linearly orderable additive commutative monoid is root-cancellative. -/
theorem eq_of_nsmul_eq_of_isLinearlyOrderable {S : Type u} [AddCommMonoid S]
    [IsLinearlyOrderable S] {k : ℕ} (hk : 0 < k) {a b : S} (hab : k • a = k • b) : a = b := by
  obtain ⟨Λ, hM, hL, hO, ι, hι⟩ := IsLinearlyOrderable.exists_injective (S := S)
  let _ := hM; let _ := hL; let _ := hO
  apply hι
  have hnsmul : ∀ {n : ℕ}, 0 < n → ∀ {x y : Λ}, x < y → n • x < n • y := fun {n} hn {x y} hxy ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; clear hn
    induction m with
    | zero => simpa using hxy
    | succ m ih =>
      rw [Nat.succ_eq_add_one] at ih ⊢
      rw [add_nsmul _ (m + 1) 1, add_nsmul _ (m + 1) 1, one_nsmul, one_nsmul]
      exact add_lt_add ih hxy
  have hmap : k • ι a = k • ι b := by rw [← map_nsmul, ← map_nsmul, hab]
  rcases lt_trichotomy (ι a) (ι b) with hlt | heq | hgt
  · exact absurd hmap (hnsmul hk hlt).ne
  · exact heq
  · exact absurd hmap.symm (hnsmul hk hgt).ne

/-- Positive witness: `Fin 1 → ℤ` is nontrivial and linearly orderable. -/
theorem isLinearlyOrderable_pi_int_one :
    Nontrivial (Fin 1 → ℤ) ∧ IsLinearlyOrderable (Fin 1 → ℤ) :=
  ⟨inferInstance, inferInstance⟩

/-- Negative witness: the torsion group `ZMod 2` is not linearly orderable. -/
theorem not_isLinearlyOrderable_zmod_two : ¬ IsLinearlyOrderable (ZMod 2) := fun _ ↦
  one_ne_zero <| eq_of_nsmul_eq_of_isLinearlyOrderable (k := 2) (by norm_num)
    (show (2 : ℕ) • (1 : ZMod 2) = (2 : ℕ) • (0 : ZMod 2) by decide)

end Orderable
end AddCommMonoid

namespace TauCeti.Toric

/-- Every dual semigroup `dualSemigroup hi σ` of a pointed cone in an integral lattice `(N, V)` is
linearly orderable. -/
noncomputable instance instIsLinearlyOrderableDualSemigroup {N : Type u} {V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) :
    AddCommMonoid.IsLinearlyOrderable (dualSemigroup hi σ) := by
  classical
  let _ := hi.free; let _ := hi.finite
  let b := Module.Free.chooseBasis ℤ N
  have : Fintype (Module.Free.ChooseBasisIndex ℤ N) := inferInstance
  let e := Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ N)
  let d := Fintype.card (Module.Free.ChooseBasisIndex ℤ N)
  let emb : dualSemigroup hi σ →+ ULift.{u} (Lex (Fin d → ℤ)) :=
    { toFun := fun m ↦ ULift.up (toLex fun j ↦ m.val (b (e.symm j)))
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine ⟨⟨ULift.{u} (Lex (Fin d → ℤ)), inferInstance, inferInstance, inferInstance, emb,
    fun m₁ m₂ hm ↦ Subtype.ext <| AddMonoidHom.ext fun n ↦ ?_⟩⟩
  have hlin : m₁.val.toIntLinearMap = m₂.val.toIntLinearMap := b.ext fun idx ↦ by
    have hval := congrFun (ofLex.congr_arg (congrArg ULift.down hm)) (e idx)
    change m₁.val (b (e.symm (e idx))) = m₂.val (b (e.symm (e idx))) at hval
    simpa [e.symm_apply_apply] using hval
  exact LinearMap.congr_fun hlin n

end TauCeti.Toric

namespace BerkovichSeminorm
section TorsionCounterexample

private lemma monomialGaussFun_zmod_two_pair (c : ℂ) (hc : c ≠ 0) :
    monomialGaussFun (trivial ℂ) (0 : TauCeti.Toric.AffineExtendedTrop (ZMod 2))
      (1 + AddMonoidAlgebra.single (1 : ZMod 2) c) = 1 := by
  let f : AddMonoidAlgebra ℂ (ZMod 2) := 1 + AddMonoidAlgebra.single 1 c
  have hf0 : f.coeff 0 = 1 := by simp [f, AddMonoidAlgebra.one_def]
  have hf1 : f.coeff 1 = c := by simp [f, AddMonoidAlgebra.one_def]
  change (trivial ℂ).monomialGaussFun 0 f = 1
  refine le_antisymm ((monomialGaussFun_le_iff (trivial ℂ) 0 f zero_le_one).mpr fun s _ ↦ ?_) ?_
  · fin_cases s
    · change (trivial ℂ) (f.coeff 0) *
          (WithTop.expNeg ((0 : TauCeti.Toric.AffineExtendedTrop _) 0) : ℝ) ≤ 1
      rw [hf0, trivial_of_ne_zero (one_ne_zero' ℂ), TauCeti.Toric.AffineExtendedTrop.zero_apply,
        WithTop.expNeg_zero]; norm_num
    · change (trivial ℂ) (f.coeff 1) *
          (WithTop.expNeg ((0 : TauCeti.Toric.AffineExtendedTrop _) 1) : ℝ) ≤ 1
      rw [hf1, trivial_of_ne_zero hc, TauCeti.Toric.AffineExtendedTrop.zero_apply,
        WithTop.expNeg_zero]; norm_num
  · have h := term_le_monomialGaussFun (trivial ℂ) 0 f 0
    rw [hf0, trivial_of_ne_zero (one_ne_zero' ℂ)] at h; simpa using h

/-- On `ℂ[ℤ/2ℤ]` with `v_triv = trivial ℂ` and `x = 0`, `1 + χ^1` has monomial Gauss value `1`. -/
theorem monomialGaussFun_zmod_two_add :
    monomialGaussFun (trivial ℂ) (0 : TauCeti.Toric.AffineExtendedTrop (ZMod 2))
      (1 + AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℂ)) = 1 :=
  monomialGaussFun_zmod_two_pair 1 (one_ne_zero' ℂ)

/-- On `ℂ[ℤ/2ℤ]` with `v_triv = trivial ℂ` and `x = 0`, `1 - χ^1` has monomial Gauss value `1`. -/
theorem monomialGaussFun_zmod_two_sub :
    monomialGaussFun (trivial ℂ) (0 : TauCeti.Toric.AffineExtendedTrop (ZMod 2))
      (1 - AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℂ)) = 1 := by
  rw [sub_eq_add_neg, ← AddMonoidAlgebra.single_neg]
  exact monomialGaussFun_zmod_two_pair (-1) (neg_ne_zero.mpr (one_ne_zero' ℂ))

/-- In `ℂ[ℤ/2ℤ]`, `(1 + χ^1) * (1 - χ^1) = 0`. -/
theorem mul_zmod_two_add_sub_eq_zero :
    (1 + AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℂ)) *
      (1 - AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℂ)) = 0 := by
  have hsq : AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℂ) *
      AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℂ) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, show (1 : ZMod 2) + 1 = 0 by decide, mul_one,
      AddMonoidAlgebra.one_def]
  rw [show (1 + AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℂ)) *
      (1 - AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℂ)) =
      1 - AddMonoidAlgebra.single 1 1 * AddMonoidAlgebra.single 1 1 by ring, hsq, sub_self]

/-- Torsion sharpness counterexample: on `ℂ[ℤ/2ℤ]`, `monomialGaussFun (trivial ℂ) 0` is not
multiplicative and therefore fails `IsBerkovichSeminorm`. -/
theorem not_isBerkovichSeminorm_monomialGaussFun_zmod_two :
    ¬ IsBerkovichSeminorm
        (monomialGaussFun (trivial ℂ) (0 : TauCeti.Toric.AffineExtendedTrop (ZMod 2))) := fun h ↦ by
  have hmul := (isBerkovichSeminorm_iff.mp h).2.2.2.2.2
    (1 + AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℂ))
    (1 - AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℂ))
  rw [mul_zmod_two_add_sub_eq_zero, monomialGaussFun_zero, monomialGaussFun_zmod_two_add,
    monomialGaussFun_zmod_two_sub, mul_one] at hmul
  exact zero_ne_one hmul

end TorsionCounterexample

/-! ### 3. Payne's Gauss Skeleton Section and Projective Limit Comparison -/

section GaussSkeleton

variable {R S : Type*} [CommRing R] [AddCommMonoid S]

private lemma exists_mem_support_eq_monomialGaussFun (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) {f : AddMonoidAlgebra R S}
    (hpos : 0 < monomialGaussFun v₀ x f) :
    ∃ s ∈ f.coeff.support, v₀ (f.coeff s) * (WithTop.expNeg (x s) : ℝ) =
      monomialGaussFun v₀ x f := by
  have hne : f.coeff.support.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hpos.ne' (by rw [monomialGaussFun_def, hemp]; simp)
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup' hne
    fun s ↦ v₀.toNNReal (f.coeff s) * WithTop.expNeg (x s)
  refine ⟨s, hs, ?_⟩
  have hnn : (f.coeff.support.sup fun t ↦ v₀.toNNReal (f.coeff t) * WithTop.expNeg (x t)) =
      v₀.toNNReal (f.coeff s) * WithTop.expNeg (x s) := by
    rw [← Finset.sup'_eq_sup hne, hsup]
  have hcoe := congrArg (fun u : ℝ≥0 ↦ (u : ℝ)) hnn.symm
  rwa [NNReal.coe_mul, coe_toNNReal] at hcoe

/-- On a linearly orderable additive commutative monoid `S`, `monomialGaussFun v₀ x` is
multiplicative for every `v₀ : BerkovichSeminorm R` and `x : AffineExtendedTrop S`. -/
theorem monomialGaussFun_mul [AddCommMonoid.IsLinearlyOrderable S] (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) (f g : AddMonoidAlgebra R S) :
    monomialGaussFun v₀ x (f * g) = monomialGaussFun v₀ x f * monomialGaussFun v₀ x g := by
  classical
  refine le_antisymm (monomialGaussFun_mul_le v₀ x f g) ?_
  set M₁ := monomialGaussFun v₀ x f
  set M₂ := monomialGaussFun v₀ x g
  rcases (show 0 ≤ M₁ from monomialGaussFun_nonneg v₀ x f).eq_or_lt with hM₁0 | hM₁
  · rw [← hM₁0, zero_mul]; exact monomialGaussFun_nonneg v₀ x (f * g)
  rcases (show 0 ≤ M₂ from monomialGaussFun_nonneg v₀ x g).eq_or_lt with hM₂0 | hM₂
  · rw [← hM₂0, mul_zero]; exact monomialGaussFun_nonneg v₀ x (f * g)
  obtain ⟨Λ, hM, hL, hO, ι, hι⟩ := AddCommMonoid.IsLinearlyOrderable.exists_injective (S := S)
  let _ := hM; let _ := hL; let _ := hO
  let Af := f.coeff.support.filter fun s ↦ v₀ (f.coeff s) * (WithTop.expNeg (x s) : ℝ) = M₁
  let Bg := g.coeff.support.filter fun t ↦ v₀ (g.coeff t) * (WithTop.expNeg (x t) : ℝ) = M₂
  have hAf_ne : (Af.image ι).Nonempty := by
    obtain ⟨s, hs, hsM⟩ := exists_mem_support_eq_monomialGaussFun v₀ x hM₁
    exact ⟨ι s, Finset.mem_image_of_mem ι (Finset.mem_filter.mpr ⟨hs, hsM⟩)⟩
  have hBg_ne : (Bg.image ι).Nonempty := by
    obtain ⟨t, ht, htM⟩ := exists_mem_support_eq_monomialGaussFun v₀ x hM₂
    exact ⟨ι t, Finset.mem_image_of_mem ι (Finset.mem_filter.mpr ⟨ht, htM⟩)⟩
  obtain ⟨s₀, hs₀_Af, hs₀_min⟩ := Finset.mem_image.mp (Finset.min'_mem (Af.image ι) hAf_ne)
  obtain ⟨t₀, ht₀_Bg, ht₀_min⟩ := Finset.mem_image.mp (Finset.min'_mem (Bg.image ι) hBg_ne)
  have hs₀_le : ∀ s ∈ Af, ι s₀ ≤ ι s := fun s hs ↦
    hs₀_min ▸ Finset.min'_le (Af.image ι) (ι s) (Finset.mem_image_of_mem ι hs)
  have ht₀_le : ∀ t ∈ Bg, ι t₀ ≤ ι t := fun t ht ↦
    ht₀_min ▸ Finset.min'_le (Bg.image ι) (ι t) (Finset.mem_image_of_mem ι ht)
  obtain ⟨hs₀_supp, hs₀_eq⟩ := Finset.mem_filter.mp hs₀_Af
  obtain ⟨ht₀_supp, ht₀_eq⟩ := Finset.mem_filter.mp ht₀_Bg
  let u₀ := s₀ + t₀
  have hprod_eq : v₀ (f.coeff s₀ * g.coeff t₀) * (WithTop.expNeg (x u₀) : ℝ) = M₁ * M₂ := by
    rw [map_mul, show u₀ = s₀ + t₀ from rfl, map_add x, WithTop.expNeg_add, NNReal.coe_mul,
      mul_mul_mul_comm, hs₀_eq, ht₀_eq]
  have hexp_pos : 0 < (WithTop.expNeg (x u₀) : ℝ) := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (WithTop.expNeg _).val_nonneg, mul_zero] at hprod_eq
    exact (mul_pos hM₁ hM₂).ne hprod_eq
  let P := (f.coeff.support ×ˢ g.coeff.support).filter (fun p ↦ p.1 + p.2 = u₀)
  have hp₀_mem : (s₀, t₀) ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₀_supp, ht₀_supp⟩, rfl⟩
  have hlt_other : ∀ p ∈ P.erase (s₀, t₀),
      v₀ (f.coeff p.1 * g.coeff p.2) < v₀ (f.coeff s₀ * g.coeff t₀) := fun p hp ↦ by
    obtain ⟨hp_ne, hp_P⟩ := Finset.mem_erase.mp hp
    obtain ⟨hp_prod, hp_sum⟩ := Finset.mem_filter.mp hp_P
    obtain ⟨hp1_supp, hp2_supp⟩ := Finset.mem_product.mp hp_prod
    have hnot_both : ¬ (p.1 ∈ Af ∧ p.2 ∈ Bg) := fun ⟨hp1_Af, hp2_Bg⟩ ↦ by
      have hle1 := hs₀_le p.1 hp1_Af; have hle2 := ht₀_le p.2 hp2_Bg
      have hsum_ι : ι s₀ + ι t₀ = ι p.1 + ι p.2 := by rw [← map_add, ← map_add, hp_sum]
      rcases hle1.eq_or_lt with heq1 | hlt1
      · rcases hle2.eq_or_lt with heq2 | hlt2
        · exact hp_ne (Prod.ext (hι heq1.symm) (hι heq2.symm))
        · exact (add_lt_add_of_le_of_lt hle1 hlt2).ne hsum_ι
      · exact (add_lt_add_of_lt_of_le hlt1 hle2).ne hsum_ι
    have hterm_lt : v₀ (f.coeff p.1 * g.coeff p.2) * (WithTop.expNeg (x u₀) : ℝ) < M₁ * M₂ := by
      rw [map_mul, ← hp_sum, map_add x, WithTop.expNeg_add, NNReal.coe_mul, mul_mul_mul_comm]
      by_cases hp1_Af : p.1 ∈ Af
      · have hp2_lt : v₀ (g.coeff p.2) * (WithTop.expNeg (x p.2) : ℝ) < M₂ :=
          lt_of_le_of_ne (term_le_monomialGaussFun v₀ x g p.2) fun heq ↦
            hnot_both ⟨hp1_Af, Finset.mem_filter.mpr ⟨hp2_supp, heq⟩⟩
        rw [(Finset.mem_filter.mp hp1_Af).2]; exact mul_lt_mul_of_pos_left hp2_lt hM₁
      · have hp1_lt : v₀ (f.coeff p.1) * (WithTop.expNeg (x p.1) : ℝ) < M₁ :=
          lt_of_le_of_ne (term_le_monomialGaussFun v₀ x f p.1) fun heq ↦
            hp1_Af (Finset.mem_filter.mpr ⟨hp1_supp, heq⟩)
        exact (mul_le_mul_of_nonneg_left (term_le_monomialGaussFun v₀ x g p.2)
          (mul_nonneg (v₀.apply_nonneg _) (WithTop.expNeg (x p.1)).val_nonneg)).trans_lt
          (mul_lt_mul_of_pos_right hp1_lt hM₂)
    exact lt_of_mul_lt_mul_right (hprod_eq ▸ hterm_lt) hexp_pos.le
  have hpos_main : 0 < v₀ (f.coeff s₀ * g.coeff t₀) := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (v₀.apply_nonneg _), zero_mul] at hprod_eq
    exact (mul_pos hM₁ hM₂).ne hprod_eq
  have hsum_erase : v₀ (∑ p ∈ P.erase (s₀, t₀), f.coeff p.1 * g.coeff p.2) <
      v₀ (f.coeff s₀ * g.coeff t₀) := by
    have hfin : ∀ Q : Finset (S × S),
        (∀ p ∈ Q, v₀ (f.coeff p.1 * g.coeff p.2) < v₀ (f.coeff s₀ * g.coeff t₀)) →
        v₀ (∑ p ∈ Q, f.coeff p.1 * g.coeff p.2) < v₀ (f.coeff s₀ * g.coeff t₀) := fun Q ↦ by
      induction Q using Finset.induction_on with
      | empty => intro _; simpa using hpos_main
      | @insert p Q hp ih =>
        intro hQ; rw [Finset.sum_insert hp]
        exact (v₀.map_add_le_max _ _).trans_lt (max_lt (hQ p (Finset.mem_insert_self p Q))
          (ih fun q hq ↦ hQ q (Finset.mem_insert_of_mem hq)))
    exact hfin _ hlt_other
  have hv_u₀ : v₀ ((f * g).coeff u₀) = v₀ (f.coeff s₀ * g.coeff t₀) := by
    have h1 : (f * g).coeff u₀ = ∑ p ∈ P, f.coeff p.1 * g.coeff p.2 := by
      rw [AddMonoidAlgebra.coeff_mul]
      simp only [P, Finsupp.sum, Finset.sum_filter, Finset.sum_product]
    rw [h1, ← Finset.add_sum_erase _ _ hp₀_mem]
    exact v₀.map_add_eq_left_of_lt hsum_erase
  exact (hprod_eq.symm.trans (by rw [← hv_u₀])).trans_le (term_le_monomialGaussFun v₀ x (f * g) u₀)

/-- On a linearly orderable additive commutative monoid `S`, `monomialGaussFun v₀ x` satisfies
`IsBerkovichSeminorm`. -/
theorem isBerkovichSeminorm_monomialGaussFun [AddCommMonoid.IsLinearlyOrderable S]
    (v₀ : BerkovichSeminorm R) (x : TauCeti.Toric.AffineExtendedTrop S) :
    IsBerkovichSeminorm (monomialGaussFun v₀ x) :=
  ⟨monomialGaussFun_zero v₀ x, monomialGaussFun_one v₀ x, monomialGaussFun_nonneg v₀ x,
    monomialGaussFun_neg v₀ x, monomialGaussFun_add_le_max v₀ x, monomialGaussFun_mul v₀ x⟩

/-- Payne's Gauss skeleton section `σ_{v₀}(x) : BerkovichSeminorm (AddMonoidAlgebra R S)`. -/
noncomputable def gaussSkeleton [AddCommMonoid.IsLinearlyOrderable S] (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) : BerkovichSeminorm (AddMonoidAlgebra R S) :=
  ofIsBerkovichSeminorm (monomialGaussFun v₀ x) (isBerkovichSeminorm_monomialGaussFun v₀ x)

/-- Definitional unfolding of `BerkovichSeminorm.gaussSkeleton`. -/
theorem gaussSkeleton_def [AddCommMonoid.IsLinearlyOrderable S] (v₀ : BerkovichSeminorm R)
    (x : TauCeti.Toric.AffineExtendedTrop S) :
    gaussSkeleton v₀ x =
      ofIsBerkovichSeminorm (monomialGaussFun v₀ x) (isBerkovichSeminorm_monomialGaussFun v₀ x) :=
  rfl

/-- Evaluation of `gaussSkeleton v₀ x` at `f` equals `monomialGaussFun v₀ x f`. -/
@[simp, grind =] theorem gaussSkeleton_apply [AddCommMonoid.IsLinearlyOrderable S]
    (v₀ : BerkovichSeminorm R) (x : TauCeti.Toric.AffineExtendedTrop S) (f : AddMonoidAlgebra R S) :
    gaussSkeleton v₀ x f = monomialGaussFun v₀ x f := rfl

/-- Evaluating `gaussSkeleton v₀ x` on a single monomial `single s c`. -/
@[grind =] theorem gaussSkeleton_single [AddCommMonoid.IsLinearlyOrderable S]
    (v₀ : BerkovichSeminorm R) (x : TauCeti.Toric.AffineExtendedTrop S) (s : S) (c : R) :
    gaussSkeleton v₀ x (AddMonoidAlgebra.single s c) = v₀ c * (WithTop.expNeg (x s) : ℝ) :=
  monomialGaussFun_single v₀ x s c

/-- `gaussSkeleton v₀` is a right inverse (section) to `monoidAlgTrop R S`. -/
@[simp, grind =] theorem monoidAlgTrop_gaussSkeleton [AddCommMonoid.IsLinearlyOrderable S]
    (v₀ : BerkovichSeminorm R) (x : TauCeti.Toric.AffineExtendedTrop S) :
    monoidAlgTrop R S (gaussSkeleton v₀ x) = x := by
  ext s
  have h1 : (gaussSkeleton v₀ x).toNNReal (AddMonoidAlgebra.single s 1) = WithTop.expNeg (x s) := by
    ext; simp
  rw [monoidAlgTrop_apply, h1, WithTop.negLog_expNeg]

/-- `monoidAlgTrop R S` is surjective whenever `S` is linearly orderable and `BerkovichSeminorm R`
is nonempty. -/
theorem surjective_monoidAlgTrop [AddCommMonoid.IsLinearlyOrderable S]
    (hR : Nonempty (BerkovichSeminorm R)) : Function.Surjective (monoidAlgTrop R S) := by
  obtain ⟨v₀⟩ := hR
  exact Function.RightInverse.surjective (monoidAlgTrop_gaussSkeleton (S := S) v₀)

/-- Continuity of Payne's Gauss skeleton map `gaussSkeleton v₀`. -/
@[continuity, fun_prop] theorem continuous_gaussSkeleton [AddCommMonoid.IsLinearlyOrderable S]
    (v₀ : BerkovichSeminorm R) : Continuous (gaussSkeleton (S := S) v₀) := by
  rw [isInducing_coe.continuous_iff, continuous_pi_iff]
  intro f; refine NNReal.continuous_coe.comp ?_
  have hfin : ∀ T : Finset S, Continuous fun x : TauCeti.Toric.AffineExtendedTrop S ↦
      T.sup fun s ↦ v₀.toNNReal (f.coeff s) * WithTop.expNeg (x s) := fun T ↦ by
    classical
    induction T using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert s T _ ih =>
      simp only [Finset.sup_insert]
      refine (continuous_const.mul ?_).max ih
      exact WithTop.continuous_expNeg.comp (TauCeti.Toric.AffineExtendedTrop.continuous_eval s)
  exact hfin f.coeff.support

/-- Payne's Section Theorem: `gaussSkeleton v₀` is a closed topological embedding. -/
theorem isClosedEmbedding_gaussSkeleton [AddCommMonoid.IsLinearlyOrderable S]
    (v₀ : BerkovichSeminorm R) : Topology.IsClosedEmbedding (gaussSkeleton (S := S) v₀) :=
  Function.LeftInverse.isClosedEmbedding (monoidAlgTrop_gaussSkeleton (S := S) v₀)
    (monoidAlgTrop R S).continuous (continuous_gaussSkeleton v₀)

/-- Equalizer formula for the toric Berkovich skeleton `Set.range (gaussSkeleton v₀)`. -/
theorem range_gaussSkeleton [AddCommMonoid.IsLinearlyOrderable S] (v₀ : BerkovichSeminorm R) :
    Set.range (gaussSkeleton (S := S) v₀) =
      {v : BerkovichSeminorm (AddMonoidAlgebra R S) |
        gaussSkeleton v₀ (monoidAlgTrop R S v) = v} := by
  ext v; exact ⟨by rintro ⟨x, rfl⟩; simp [monoidAlgTrop_gaussSkeleton], fun hv ↦ ⟨_, hv⟩⟩

end GaussSkeleton

private lemma isClosedEmbedding_of_comp_t2 {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] {f : X → Y} {π : Y → Z}
    (hf : Continuous f) (hπ : Continuous π) (hcomp : Topology.IsClosedEmbedding (π ∘ f)) :
    Topology.IsClosedEmbedding f := by
  refine ⟨hcomp.isEmbedding.of_comp hf hπ, isClosed_of_closure_subset fun y hy ↦ ?_⟩
  have hπy_cl : π y ∈ closure (Set.range (π ∘ f)) := by
    rw [Set.range_comp]; exact image_closure_subset_closure_image hπ ⟨y, hy, rfl⟩
  obtain ⟨x, hx⟩ : π y ∈ Set.range (π ∘ f) := hcomp.isClosed_range.closure_eq ▸ hπy_cl
  refine ⟨x, ?_⟩
  by_contra hne
  obtain ⟨Ux, Uy, hUx, hUy, hfx, hyU, hdisj⟩ := t2_separation hne
  obtain ⟨W, hW, hpreW⟩ := hcomp.isInducing.isOpen_iff.mp (hUx.preimage hf)
  have hxW : (π ∘ f) x ∈ W := by change x ∈ (π ∘ f) ⁻¹' W; rwa [hpreW]
  have hyW : y ∈ Uy ∩ π ⁻¹' W := ⟨hyU, by change π y ∈ W; rwa [← hx]⟩
  obtain ⟨_, ⟨hUy', hW'⟩, ⟨x', rfl⟩⟩ :=
    mem_closure_iff.mp hy (Uy ∩ π ⁻¹' W) (hUy.inter (hW.preimage hπ)) hyW
  exact Set.disjoint_left.mp hdisj (by change x' ∈ f ⁻¹' Ux; rwa [← hpreW]) hUy'

section ProjectiveLimit

variable {A : Type u} [CommRing A]

/-- Universal pointwise logarithmic map `Λ_A : BerkovichSeminorm A → (A → WithTop ℝ)`. -/
noncomputable def universalLog (v : BerkovichSeminorm A) (a : A) : WithTop ℝ :=
  WithTop.negLog (v.toNNReal a)

/-- Definitional unfolding of `BerkovichSeminorm.universalLog`. -/
theorem universalLog_def (v : BerkovichSeminorm A) (a : A) :
    universalLog v a = WithTop.negLog (v.toNNReal a) := rfl

/-- `universalLog v` maps `0` to `⊤`. -/
@[simp, grind =] theorem universalLog_zero (v : BerkovichSeminorm A) : universalLog v 0 = ⊤ := by
  rw [universalLog_def, toNNReal_zero, WithTop.negLog_zero]

/-- `universalLog v` maps `1` to `0`. -/
@[simp, grind =] theorem universalLog_one (v : BerkovichSeminorm A) : universalLog v 1 = 0 := by
  rw [universalLog_def, toNNReal_one, WithTop.negLog_one]

/-- `universalLog v` is invariant under negation. -/
@[simp, grind =] theorem universalLog_neg (v : BerkovichSeminorm A) (a : A) :
    universalLog v (-a) = universalLog v a := by
  rw [universalLog_def, universalLog_def, toNNReal_neg]

/-- `universalLog v` converts multiplication into extended real addition. -/
@[simp, grind =] theorem universalLog_mul (v : BerkovichSeminorm A) (a b : A) :
    universalLog v (a * b) = universalLog v a + universalLog v b := by
  rw [universalLog_def, toNNReal_mul, WithTop.negLog_mul, ← universalLog_def, ← universalLog_def]

/-- Ultrametric inequality in additive logarithmic form:
`min (universalLog v a) (universalLog v b) ≤ universalLog v (a + b)`. -/
theorem min_le_universalLog_add (v : BerkovichSeminorm A) (a b : A) :
    min (universalLog v a) (universalLog v b) ≤ universalLog v (a + b) := by
  have hle : OrderDual.toDual (v.toNNReal a) ⊓ OrderDual.toDual (v.toNNReal b) ≤
      OrderDual.toDual (v.toNNReal (a + b)) := v.toNNReal_add_le_max a b
  have hmono := WithTop.nnrealNegLogOrderIso.monotone hle
  rwa [WithTop.nnrealNegLogOrderIso.map_inf] at hmono

/-- Continuity of the universal pointwise logarithmic map `universalLog`. -/
@[continuity, fun_prop] theorem continuous_universalLog : Continuous (universalLog (A := A)) :=
  continuous_pi fun a ↦ WithTop.continuous_negLog.comp (continuous_toNNReal_eval a)

/-- Explicit additive-valuation range of `universalLog` in `A → WithTop ℝ`. -/
theorem range_universalLog :
    Set.range (universalLog (A := A)) =
      {w : A → WithTop ℝ | w 0 = ⊤ ∧ w 1 = 0 ∧ (∀ a, w (-a) = w a) ∧
        (∀ a b, w (a * b) = w a + w b) ∧ ∀ a b, min (w a) (w b) ≤ w (a + b)} := by
  ext w; refine ⟨?_, fun ⟨hw0, hw1, hwn, hwm, hwa⟩ ↦ ?_⟩
  · rintro ⟨v, rfl⟩
    exact ⟨universalLog_zero v, universalLog_one v, universalLog_neg v, universalLog_mul v,
      min_le_universalLog_add v⟩
  · let f : A → ℝ := fun a ↦ (WithTop.expNeg (w a) : ℝ)
    have hf : IsBerkovichSeminorm f := by
      rw [isBerkovichSeminorm_iff]
      refine ⟨by simp [f, hw0], by simp [f, hw1], fun a ↦ (WithTop.expNeg (w a)).val_nonneg,
        fun a ↦ by simp [f, hwn a], fun a b ↦ ?_, fun a b ↦ by simp [f, hwm a b]⟩
      have hwa' : w a ⊓ w b ≤ w (a + b) := hwa a b
      have hmono := WithTop.nnrealNegLogOrderIso.symm.monotone hwa'
      rwa [WithTop.nnrealNegLogOrderIso.symm.map_inf] at hmono
    refine ⟨ofIsBerkovichSeminorm f hf, funext fun a ↦ ?_⟩
    have hnn : (ofIsBerkovichSeminorm f hf).toNNReal a = WithTop.expNeg (w a) := by ext; rfl
    rw [universalLog_def, hnn, WithTop.negLog_expNeg]

/-- `universalLog : BerkovichSeminorm A → (A → WithTop ℝ)` is a closed topological embedding. -/
theorem isClosedEmbedding_universalLog : Topology.IsClosedEmbedding (universalLog (A := A)) := by
  let invMap : (A → WithTop ℝ) → (A → ℝ) := fun w a ↦ (WithTop.expNeg (w a) : ℝ)
  have hcont_inv : Continuous invMap :=
    continuous_pi fun a ↦ NNReal.continuous_coe.comp
      (WithTop.continuous_expNeg.comp (continuous_apply a))
  have hcomp : invMap ∘ universalLog (A := A) = (DFunLike.coe : BerkovichSeminorm A → A → ℝ) := by
    ext v a; change (WithTop.expNeg (WithTop.negLog (v.toNNReal a)) : ℝ) = v a
    rw [WithTop.expNeg_negLog, coe_toNNReal]
  refine ⟨⟨Topology.IsInducing.of_comp continuous_universalLog hcont_inv
      (hcomp.symm ▸ isInducing_coe),
    Function.Injective.of_comp (f := invMap) (hcomp.symm ▸ DFunLike.coe_injective)⟩, ?_⟩
  rw [range_universalLog]
  have heq : {w : A → WithTop ℝ | w 0 = ⊤ ∧ w 1 = 0 ∧ (∀ a, w (-a) = w a) ∧
      (∀ a b, w (a * b) = w a + w b) ∧ ∀ a b, min (w a) (w b) ≤ w (a + b)} =
      ({w | w 0 = ⊤} ∩ {w | w 1 = 0}) ∩ ((⋂ a : A, {w | w (-a) = w a}) ∩
        (⋂ (a : A) (b : A), {w | w (a * b) = w a + w b})) ∩
      ⋂ (a : A) (b : A), {w | min (w a) (w b) ≤ w (a + b)} := by ext w; simp [and_assoc]
  rw [heq]
  exact (((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const)).inter
    ((isClosed_iInter fun a ↦ isClosed_eq (continuous_apply (-a)) (continuous_apply a)).inter
      (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
        isClosed_eq (continuous_apply (a * b))
          ((continuous_apply a).add (continuous_apply b))))).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_le ((continuous_apply a).min (continuous_apply b)) (continuous_apply (a + b)))

variable (A) in
/-- Index type `ℐ_free(A)` of free pre-logarithmic coordinate homomorphisms `ℕ^r → (A, ·)`. -/
abbrev FreeCoordHom : Type u := Σ r : ℕ, Multiplicative (Fin r → ℕ) →* A

variable (A) in
/-- Projective limit subset `{y | ∀ g : (ℕ^r, α) → (ℕ^s, β), g^trop (y β) = y α}` inside the
ambient product `(∀ p : FreeCoordHom A, AffineExtendedTrop (Fin p.1 → ℕ) : Type u)`. -/
def freeCoordTropLimit :
    Set (∀ p : FreeCoordHom A, TauCeti.Toric.AffineExtendedTrop (Fin p.1 → ℕ) : Type u) :=
  {y | ∀ (p q : FreeCoordHom A) (g : (Fin p.1 → ℕ) →+ (Fin q.1 → ℕ)),
    (∀ u : Fin p.1 → ℕ, q.2 (ofAdd (g u)) = p.2 (ofAdd u)) →
      TauCeti.Toric.AffineExtendedTrop.comap g (y q) = y p}

variable (A) in
/-- Projective limit space `lim_{(ℕ^r, α) ∈ ℐ_free(A)} Trop(ℕ^r)` realized as the closed subspace
`↥(freeCoordTropLimit A)` of compatible coordinate tropicalizations. -/
abbrev FreeCoordTropLimit : Type u := ↥(freeCoordTropLimit A)

/-- Membership characterization of the projective limit `freeCoordTropLimit A`. -/
@[grind =] theorem mem_freeCoordTropLimit_iff
    {y : (∀ p : FreeCoordHom A, TauCeti.Toric.AffineExtendedTrop (Fin p.1 → ℕ) : Type u)} :
    y ∈ freeCoordTropLimit A ↔
      ∀ (p q : FreeCoordHom A) (g : (Fin p.1 → ℕ) →+ (Fin q.1 → ℕ)),
        (∀ u : Fin p.1 → ℕ, q.2 (ofAdd (g u)) = p.2 (ofAdd u)) →
          TauCeti.Toric.AffineExtendedTrop.comap g (y q) = y p := Iff.rfl

/-- `freeCoordTropLimit A` is closed in the ambient product of affine extended tropicalizations. -/
theorem isClosed_freeCoordTropLimit : IsClosed (freeCoordTropLimit A) := by
  have heq : freeCoordTropLimit A =
      ⋂ (p : FreeCoordHom A) (q : FreeCoordHom A) (g : (Fin p.1 → ℕ) →+ (Fin q.1 → ℕ))
        (_ : ∀ u : Fin p.1 → ℕ, q.2 (ofAdd (g u)) = p.2 (ofAdd u)),
        {y | TauCeti.Toric.AffineExtendedTrop.comap g (y q) = y p} := by
    ext y; simp [mem_freeCoordTropLimit_iff]
  rw [heq]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ isClosed_iInter fun g ↦
    isClosed_iInter fun _ ↦
      isClosed_eq ((TauCeti.Toric.AffineExtendedTrop.comap g).continuous.comp (continuous_apply q))
        (continuous_apply p)

/-- Projective-limit cone map `trop_{ℐ_free(A)} : BerkovichSeminorm A → FreeCoordTropLimit A`. -/
noncomputable def toFreeCoordTropLimit (v : BerkovichSeminorm A) : FreeCoordTropLimit A :=
  ⟨fun p ↦ coordTrop p.2 v, fun _ _ _ hg ↦ by
    simpa using comap_coordTrop (φ := RingHom.id A) hg v⟩

/-- Definitional unfolding of `BerkovichSeminorm.toFreeCoordTropLimit`. -/
theorem toFreeCoordTropLimit_def (v : BerkovichSeminorm A) :
    toFreeCoordTropLimit v = ⟨fun p ↦ coordTrop p.2 v, fun _ _ _ hg ↦ by
      simpa using comap_coordTrop (φ := RingHom.id A) hg v⟩ := rfl

/-- Componentwise evaluation of `BerkovichSeminorm.toFreeCoordTropLimit v` at `p : FreeCoordHom A`.
-/
@[simp, grind =] theorem coe_toFreeCoordTropLimit_apply (v : BerkovichSeminorm A)
    (p : FreeCoordHom A) : (toFreeCoordTropLimit v).val p = coordTrop p.2 v := rfl

/-- Continuity of `toFreeCoordTropLimit : BerkovichSeminorm A → FreeCoordTropLimit A`. -/
@[continuity, fun_prop] theorem continuous_toFreeCoordTropLimit :
    Continuous (toFreeCoordTropLimit (A := A)) :=
  Continuous.subtype_mk (continuous_pi fun p : FreeCoordHom A ↦ (coordTrop p.2).continuous) _

/-- Rank-one free coordinate homomorphism `ℕ¹ →* A` sending `u` to `a ^ (u 0)`. -/
def rankOneFreeCoordHom (a : A) : FreeCoordHom A :=
  ⟨1, { toFun := fun m ↦ a ^ (toAdd m 0)
        map_one' := by change a ^ ((0 : Fin 1 → ℕ) 0) = 1; simp
        map_mul' := fun m₁ m₂ ↦ by
          change a ^ ((toAdd m₁ + toAdd m₂) 0) = a ^ (toAdd m₁ 0) * a ^ (toAdd m₂ 0)
          rw [Pi.add_apply, pow_add] }⟩

/-- Evaluation of the coordinate homomorphism in `rankOneFreeCoordHom a`. -/
@[simp, grind =] theorem rankOneFreeCoordHom_snd_apply (a : A) (u : Fin 1 → ℕ) :
    (rankOneFreeCoordHom a).snd (ofAdd u) = a ^ (u 0) := rfl

/-- Continuous projection `FreeCoordTropLimit A → (A → WithTop ℝ)` evaluating at `(ℕ¹, α_a)`. -/
def freeCoordTropLimitToUniversalLog (y : FreeCoordTropLimit A) (a : A) : WithTop ℝ :=
  y.val (rankOneFreeCoordHom a) (fun _ ↦ 1)

/-- Definitional unfolding of `freeCoordTropLimitToUniversalLog`. -/
theorem freeCoordTropLimitToUniversalLog_def (y : FreeCoordTropLimit A) (a : A) :
    freeCoordTropLimitToUniversalLog y a = y.val (rankOneFreeCoordHom a) (fun _ ↦ 1) := rfl

/-- Continuity of `freeCoordTropLimitToUniversalLog`. -/
@[continuity, fun_prop] theorem continuous_freeCoordTropLimitToUniversalLog :
    Continuous (freeCoordTropLimitToUniversalLog (A := A)) :=
  continuous_pi fun a ↦
    (TauCeti.Toric.AffineExtendedTrop.continuous_eval (fun _ : Fin 1 ↦ (1 : ℕ))).comp
      ((continuous_apply (rankOneFreeCoordHom a)).comp continuous_subtypeVal)

/-- Composing `toFreeCoordTropLimit` with `freeCoordTropLimitToUniversalLog` recovers
`universalLog`. -/
@[simp, grind =] theorem freeCoordTropLimitToUniversalLog_comp_toFreeCoordTropLimit :
    freeCoordTropLimitToUniversalLog (A := A) ∘ toFreeCoordTropLimit (A := A) =
      universalLog (A := A) := by
  ext v a; change WithTop.negLog (v.toNNReal (a ^ 1)) = universalLog v a
  rw [pow_one, universalLog_def]

/-- Payne's Projective Limit Closed Embedding: `toFreeCoordTropLimit` is a closed embedding. -/
theorem isClosedEmbedding_toFreeCoordTropLimit :
    Topology.IsClosedEmbedding (toFreeCoordTropLimit (A := A)) :=
  isClosedEmbedding_of_comp_t2 continuous_toFreeCoordTropLimit
    continuous_freeCoordTropLimitToUniversalLog
    (freeCoordTropLimitToUniversalLog_comp_toFreeCoordTropLimit (A := A).symm ▸
      isClosedEmbedding_universalLog)

end ProjectiveLimit
end BerkovichSeminorm

namespace BerkovichSpectrum
section ProjectiveLimit

variable {A : Type u} [SeminormedCommRing A]

/-- Restriction of `BerkovichSeminorm.toFreeCoordTropLimit` to `BerkovichSpectrum A`. -/
noncomputable def toFreeCoordTropLimit (v : BerkovichSpectrum A) :
    BerkovichSeminorm.FreeCoordTropLimit A :=
  BerkovichSeminorm.toFreeCoordTropLimit v.toBerkovichSeminorm

/-- Definitional unfolding of `BerkovichSpectrum.toFreeCoordTropLimit`. -/
theorem toFreeCoordTropLimit_def (v : BerkovichSpectrum A) :
    toFreeCoordTropLimit v = BerkovichSeminorm.toFreeCoordTropLimit v.toBerkovichSeminorm := rfl

/-- Componentwise evaluation of `BerkovichSpectrum.toFreeCoordTropLimit v` at
`p : FreeCoordHom A`. -/
@[simp, grind =] theorem coe_toFreeCoordTropLimit_apply (v : BerkovichSpectrum A)
    (p : BerkovichSeminorm.FreeCoordHom A) :
    (toFreeCoordTropLimit v).val p = BerkovichSeminorm.coordTrop p.2 v.toBerkovichSeminorm := rfl

/-- `BerkovichSpectrum.toFreeCoordTropLimit` is a closed topological embedding. -/
theorem isClosedEmbedding_toFreeCoordTropLimit :
    Topology.IsClosedEmbedding (toFreeCoordTropLimit (A := A)) :=
  BerkovichSeminorm.isClosedEmbedding_toFreeCoordTropLimit.comp
    isClosedEmbedding_toBerkovichSeminorm

/-- The image of `BerkovichSpectrum A` in `BerkovichSeminorm.FreeCoordTropLimit A` is compact. -/
theorem isCompact_range_toFreeCoordTropLimit :
    IsCompact (Set.range (toFreeCoordTropLimit (A := A))) :=
  isCompact_range isClosedEmbedding_toFreeCoordTropLimit.continuous

end ProjectiveLimit
end BerkovichSpectrum
