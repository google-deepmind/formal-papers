module

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.PureState
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

/-!
# Support Projections, Closed Left Ideals, and Faithful States on Finite-Dimensional $C^*$-Algebras

This module develops the finite-dimensional projection structure of closed left ideals and
hereditary $C^*$-subalgebras, together with positive weak-$*$ functionals, left null ideals,
support projections, and existence of faithful states on finite-dimensional unital complex
$C^*$-algebras:

1. **Left ideals and hereditary subalgebras in finite dimension**:
   - Every left ideal $L \subseteq A$ in a finite-dimensional unital complex $C^*$-algebra $A$ is
     norm-closed (`Submodule.isClosedLeftIdeal_of_mul_mem`) and admits a unique $*$-projection
     $q \in A$ (`Submodule.leftIdealGenerator`) such that $L = A q$
     (`Submodule.mem_iff_eq_mul_leftIdealGenerator`,
     `Submodule.eq_leftIdealGenerator_of_isStarProjection`).
   - Every hereditary $C^*$-subalgebra $B \subseteq A$ admits a unique $*$-projection $p \in A$
     (`NonUnitalStarSubalgebra.IsHereditary.cornerProjection`) such that $B = p A p$
     (`NonUnitalStarSubalgebra.IsHereditary.corner_cornerProjection`,
     `NonUnitalStarSubalgebra.IsHereditary.eq_cornerProjection_of_corner_eq`).
2. **Positive functionals, faithfulness, and left null ideals**:
   - `WeakDual.IsPositive`, `WeakDual.IsPositive.map_star`, Cauchy--Schwarz
     (`WeakDual.IsPositive.norm_map_star_mul_sq_le`), `WeakDual.IsFaithful`, and the closed left
     null ideal `WeakDual.leftNullIdeal`.
3. **Support projections and existence of faithful states**:
   - In finite dimension, every positive functional $\omega$ has a support $*$-projection
     `WeakDual.supportProjection` ($p_\omega = 1 - q_\omega$), annihilating $1 - p_\omega$ on both
     sides, faithful on the corner $p_\omega A p_\omega$, equal to $1$ iff $\omega$ is faithful, and
     for states satisfying $\omega(q) = 1 \iff p_\omega \le q \iff p_\omega q = p_\omega$.
   - Every nontrivial finite-dimensional unital $C^*$-algebra admits a faithful state
     (`CStarAlgebra.exists_isFaithful_mem_stateSpace`).
4. **Concrete non-abelian witnesses**:
   - On the non-abelian finite-dimensional $C^*$-algebra
     `EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)`, the pure vector state at
     `EuclideanSpace.single 0 1` has rank-one support projection strictly between $0$ and $1$ and
     is not faithful, whereas the equal average of the two basis vector states is faithful with
     support projection $1$.

## Main declarations

- `Submodule.isClosedLeftIdeal_of_mul_mem`, `Submodule.leftIdealGenerator`,
  `Submodule.isStarProjection_leftIdealGenerator`, `Submodule.leftIdealGenerator_mem`,
  `Submodule.mem_iff_eq_mul_leftIdealGenerator`,
  `Submodule.mem_iff_mul_one_sub_leftIdealGenerator`,
  `Submodule.mem_iff_exists_mul_leftIdealGenerator`, `Submodule.leftIdealGenerator_spec`,
  `Submodule.eq_leftIdealGenerator_of_isStarProjection`,
  `Submodule.existsUnique_isStarProjection_leftIdeal`.
- `NonUnitalStarSubalgebra.IsHereditary.cornerProjection`,
  `NonUnitalStarSubalgebra.IsHereditary.isStarProjection_cornerProjection`,
  `NonUnitalStarSubalgebra.IsHereditary.corner_cornerProjection`,
  `NonUnitalStarSubalgebra.IsHereditary.eq_cornerProjection_of_corner_eq`,
  `NonUnitalStarSubalgebra.IsHereditary.existsUnique_isStarProjection_corner_eq`.
- `WeakDual.IsPositive`, `WeakDual.isPositive_of_mem_stateSpace`, `WeakDual.IsPositive.map_star`,
  `WeakDual.IsPositive.norm_map_star_mul_sq_le`, `WeakDual.IsFaithful`,
  `WeakDual.isFaithful_iff_forall_nonneg_re_pos`, `WeakDual.isFaithful_iff_forall_nonneg_pos`,
  `WeakDual.leftNullIdeal`, `WeakDual.isClosedLeftIdeal_leftNullIdeal`,
  `WeakDual.IsPositive.apply_eq_zero_of_mem_leftNullIdeal`.
- `WeakDual.supportProjection`, `WeakDual.isStarProjection_supportProjection`,
  `WeakDual.apply_mul_one_sub_supportProjection`, `WeakDual.apply_one_sub_supportProjection_mul`,
  `WeakDual.apply_mul_supportProjection`, `WeakDual.apply_supportProjection_mul`,
  `WeakDual.apply_supportProjection_mul_supportProjection`,
  `WeakDual.apply_star_mul_self_eq_zero_iff`,
  `WeakDual.apply_pos_of_mem_corner_supportProjection`,
  `WeakDual.re_apply_pos_of_mem_corner_supportProjection`,
  `WeakDual.isFaithful_iff_supportProjection_eq_one`,
  `WeakDual.apply_supportProjection_eq_one`,
  `WeakDual.apply_eq_one_iff_supportProjection_le`,
  `WeakDual.apply_eq_one_iff_supportProjection_mul_eq`,
  `CStarAlgebra.exists_isFaithful_mem_stateSpace`.
- `WeakDual.vectorFunctional`, `CStarAlgebra.noncomm_euclideanFinTwo_clm`,
  `CStarAlgebra.supportProjection_vectorFunctional_finTwo_single_zero`,
  `CStarAlgebra.isFaithful_normalizedTrace_finTwo`.

## References

* J. P. McCarthy, *The Ergodic Theorem for Random Walks on Finite Quantum Groups*,
  arXiv:2004.01234 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace

/-! ### Left Ideals and Hereditary Subalgebras in Finite Dimension -/

namespace Submodule

section LeftIdealProjection

variable {A : Type*}

/-- In a finite-dimensional complex $C^*$-algebra, every left ideal is automatically norm-closed. -/
theorem isClosedLeftIdeal_of_mul_mem [NonUnitalCStarAlgebra A] [FiniteDimensional ℂ A]
    {L : Submodule ℂ A} (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) : L.IsClosedLeftIdeal :=
  ⟨L.isClosed_of_finiteDimensional, hL⟩

private lemma finite_spectrum_real_of_finiteDimensional [CStarAlgebra A] [FiniteDimensional ℂ A]
    (c : A) : (spectrum ℝ c).Finite := by
  have hspec : spectrum ℂ c = spectrum ℂ (Algebra.lmul ℂ A c) := by
    ext z
    rw [spectrum.mem_iff, spectrum.mem_iff, ← (Algebra.lmul ℂ A).commutes z, ← map_sub,
      Algebra.lmul_isUnit_iff]
  have hfinC : (spectrum ℂ c).Finite := by
    rw [hspec]
    exact Module.End.finite_spectrum (Algebra.lmul ℂ A c)
  refine (hfinC.preimage (algebraMap ℝ ℂ).injective.injOn).subset ?_
  intro r hr
  exact (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (a := c)).mpr hr

private lemma leftIdealGram_mem [CStarAlgebra A] [FiniteDimensional ℂ A] {L : Submodule ℂ A}
    (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) :
    (∑ i, star (Module.finBasis ℂ L i : A) * (Module.finBasis ℂ L i : A)) ∈ L :=
  L.sum_mem fun i _ ↦ hL (star (Module.finBasis ℂ L i : A)) (Module.finBasis ℂ L i).property

section

variable [CStarAlgebra A] [FiniteDimensional ℂ A]

/-- The unique $*$-projection $q \in A$ generating a left ideal $L \subseteq A$ on the right
($L = A q$) in a finite-dimensional unital complex $C^*$-algebra, constructed via the continuous
functional calculus as $\mathbf{1}_{(0, \infty)}(\sum_i b_i^* b_i)$ for a basis $(b_i)$ of $L$. -/
noncomputable def leftIdealGenerator (L : Submodule ℂ A)
    (_hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) : A :=
  cfc (fun t : ℝ ↦ if 0 < t then 1 else 0)
    (∑ i, star (Module.finBasis ℂ L i : A) * (Module.finBasis ℂ L i : A))

/-- Definitional unfolding of `Submodule.leftIdealGenerator`. -/
theorem leftIdealGenerator_def (L : Submodule ℂ A)
    (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) :
    L.leftIdealGenerator hL =
      cfc (fun t : ℝ ↦ if 0 < t then 1 else 0)
        (∑ i, star (Module.finBasis ℂ L i : A) * (Module.finBasis ℂ L i : A)) := rfl

/-- `Submodule.leftIdealGenerator L hL` is a $*$-projection in $A$. -/
theorem isStarProjection_leftIdealGenerator (L : Submodule ℂ A)
    (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) :
    IsStarProjection (L.leftIdealGenerator hL) := by
  refine TauCeti.isStarProjection_cfc fun t _ ↦ ?_
  split_ifs <;> simp

/-- The right-generating $*$-projection `Submodule.leftIdealGenerator L hL` belongs to $L$. -/
theorem leftIdealGenerator_mem (L : Submodule ℂ A)
    (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) :
    L.leftIdealGenerator hL ∈ L := by
  let c : A := ∑ i, star (Module.finBasis ℂ L i : A) * (Module.finBasis ℂ L i : A)
  have hc_sa : IsSelfAdjoint c := by
    rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (IsSelfAdjoint.star_mul_self _).star_eq
  have hfin : (spectrum ℝ c).Finite := finite_spectrum_real_of_finiteDimensional c
  let f : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t⁻¹ else 0
  have hcfc : L.leftIdealGenerator hL = cfc g c * c := by
    rw [leftIdealGenerator_def]
    calc
      cfc f c = cfc (fun t : ℝ ↦ g t * t) c := by
        refine cfc_congr fun t _ ↦ ?_
        dsimp [f, g]
        split_ifs with ht
        · exact (inv_mul_cancel₀ ht.ne').symm
        · simp
      _ = cfc g c * cfc (fun t : ℝ ↦ t) c :=
        cfc_mul g (fun t : ℝ ↦ t) c (hfin.continuousOn g) continuousOn_id
      _ = cfc g c * c := by rw [cfc_id' ℝ c hc_sa]
  rw [hcfc]
  exact hL (cfc g c) (leftIdealGram_mem hL)

end

variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]

private lemma leftIdealGram_nonneg (L : Submodule ℂ A) :
    0 ≤ ∑ i, star (Module.finBasis ℂ L i : A) * (Module.finBasis ℂ L i : A) :=
  Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _

private lemma mul_one_sub_leftIdealGenerator_eq_zero_of_mem {L : Submodule ℂ A}
    (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) {x : A} (hx : x ∈ L) :
    x * (1 - L.leftIdealGenerator hL) = 0 := by
  let c : A := ∑ i, star (Module.finBasis ℂ L i : A) * (Module.finBasis ℂ L i : A)
  have hc_nn : 0 ≤ c := leftIdealGram_nonneg L
  have hc_sa : IsSelfAdjoint c := hc_nn.isSelfAdjoint
  have hfin : (spectrum ℝ c).Finite := finite_spectrum_real_of_finiteDimensional c
  let q : A := L.leftIdealGenerator hL
  have hq : IsStarProjection q := isStarProjection_leftIdealGenerator L hL
  let f : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
  have hq_cfc : q = cfc f c := leftIdealGenerator_def L hL
  have h1q_mul_c : (1 - q) * c = 0 := by
    calc
      (1 - q) * c = cfc (fun t : ℝ ↦ (1 : ℝ) - f t) c * cfc (fun t : ℝ ↦ t) c := by
        rw [hq_cfc, ← cfc_const_one ℝ c,
          ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) f c continuousOn_const (hfin.continuousOn f),
          cfc_id' ℝ c hc_sa]
      _ = cfc (fun t : ℝ ↦ ((1 : ℝ) - f t) * t) c :=
        (cfc_mul (fun t : ℝ ↦ (1 : ℝ) - f t) (fun t : ℝ ↦ t) c
          (continuousOn_const.sub (hfin.continuousOn f)) continuousOn_id).symm
      _ = cfc (fun _ : ℝ ↦ (0 : ℝ)) c := by
        refine cfc_congr fun t ht ↦ ?_
        have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hc_nn ht
        dsimp [f]
        split_ifs with hpos
        · simp
        · have ht_eq : t = 0 := le_antisymm (not_lt.mp hpos) ht0
          simp [ht_eq]
      _ = 0 := cfc_const_zero ℝ c
  have hquad : (1 - q) * c * (1 - q) = 0 := by rw [h1q_mul_c, zero_mul]
  have hsum : (∑ i, star ((Module.finBasis ℂ L i : A) * (1 - q)) *
      ((Module.finBasis ℂ L i : A) * (1 - q))) = 0 := by
    calc
      (∑ i, star ((Module.finBasis ℂ L i : A) * (1 - q)) *
          ((Module.finBasis ℂ L i : A) * (1 - q)))
        = ∑ i, (1 - q) * (star (Module.finBasis ℂ L i : A) * (Module.finBasis ℂ L i : A)) *
            (1 - q) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [star_mul, hq.one_sub.isSelfAdjoint.star_eq]
          simp only [mul_assoc]
      _ = (1 - q) * c * (1 - q) := by
          simp only [c, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = 0 := hquad
  have hbasis_zero : ∀ i, (Module.finBasis ℂ L i : A) * (1 - q) = 0 := fun i ↦ by
    have hterm_le : star ((Module.finBasis ℂ L i : A) * (1 - q)) *
        ((Module.finBasis ℂ L i : A) * (1 - q)) ≤ 0 := by
      rw [← hsum]
      exact Finset.single_le_sum
        (f := fun j ↦ star ((Module.finBasis ℂ L j : A) * (1 - q)) *
          ((Module.finBasis ℂ L j : A) * (1 - q)))
        (fun j _ ↦ star_mul_self_nonneg _) (Finset.mem_univ i)
    have hterm_eq : star ((Module.finBasis ℂ L i : A) * (1 - q)) *
        ((Module.finBasis ℂ L i : A) * (1 - q)) = 0 :=
      le_antisymm hterm_le (star_mul_self_nonneg _)
    exact star_mul_self_eq_zero.mp hterm_eq
  let b := Module.finBasis ℂ L
  have hx_repr : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : A) := by
    have hsub := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using hsub.symm
  calc
    x * (1 - q) = (∑ i, b.repr ⟨x, hx⟩ i • (b i : A)) * (1 - q) := by
      conv_lhs => rw [hx_repr]
    _ = ∑ i, b.repr ⟨x, hx⟩ i • ((b i : A) * (1 - q)) := by
          simp only [Finset.sum_mul, smul_mul_assoc]
    _ = 0 := by
          dsimp only [b]
          simp [hbasis_zero]

/-- An element $x \in A$ lies in the left ideal $L$ if and only if
$x = x \cdot \mathrm{leftIdealGenerator}\ L\ hL$. -/
theorem mem_iff_eq_mul_leftIdealGenerator (L : Submodule ℂ A)
    (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) {x : A} :
    x ∈ L ↔ x = x * L.leftIdealGenerator hL := by
  refine ⟨fun hx ↦ ?_, fun hxq ↦ ?_⟩
  · have hzero := mul_one_sub_leftIdealGenerator_eq_zero_of_mem hL hx
    rw [mul_sub, mul_one, sub_eq_zero] at hzero
    exact hzero
  · rw [hxq]
    exact hL x (leftIdealGenerator_mem L hL)

/-- An element $x \in A$ lies in the left ideal $L$ if and only if
$x (1 - \mathrm{leftIdealGenerator}\ L\ hL) = 0$. -/
theorem mem_iff_mul_one_sub_leftIdealGenerator (L : Submodule ℂ A)
    (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) {x : A} :
    x ∈ L ↔ x * (1 - L.leftIdealGenerator hL) = 0 := by
  rw [mem_iff_eq_mul_leftIdealGenerator L hL, mul_sub, mul_one, sub_eq_zero]

/-- An element $x \in A$ lies in the left ideal $L$ if and only if $x = a \cdot q$ for some
$a \in A$, where $q = \mathrm{leftIdealGenerator}\ L\ hL$. -/
theorem mem_iff_exists_mul_leftIdealGenerator (L : Submodule ℂ A)
    (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) {x : A} :
    x ∈ L ↔ ∃ a : A, x = a * L.leftIdealGenerator hL := by
  refine ⟨fun hx ↦ ⟨x, (mem_iff_eq_mul_leftIdealGenerator L hL).mp hx⟩, ?_⟩
  rintro ⟨a, rfl⟩
  exact hL a (leftIdealGenerator_mem L hL)

/-- Specification bundle for `Submodule.leftIdealGenerator`: it is a $*$-projection generating
$L$ on the right via $x \in L \iff x = x q$. -/
theorem leftIdealGenerator_spec (L : Submodule ℂ A)
    (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) :
    IsStarProjection (L.leftIdealGenerator hL) ∧
      ∀ x : A, x ∈ L ↔ x = x * L.leftIdealGenerator hL :=
  ⟨isStarProjection_leftIdealGenerator L hL, fun _ ↦ mem_iff_eq_mul_leftIdealGenerator L hL⟩

/-- Uniqueness of the right-generating $*$-projection of a left ideal $L$: any $*$-projection
$q \in A$ satisfying $x \in L \iff x = x q$ equals `Submodule.leftIdealGenerator L hL`. -/
theorem eq_leftIdealGenerator_of_isStarProjection {L : Submodule ℂ A}
    (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) {q : A} (hq : IsStarProjection q)
    (hgen : ∀ x : A, x ∈ L ↔ x = x * q) :
    q = L.leftIdealGenerator hL := by
  let q₀ := L.leftIdealGenerator hL
  have hq₀ : IsStarProjection q₀ := isStarProjection_leftIdealGenerator L hL
  have hq_mem : q ∈ L := (hgen q).mpr hq.isIdempotentElem.eq.symm
  have hq₀_mem : q₀ ∈ L := leftIdealGenerator_mem L hL
  have h1 : q = q * q₀ := (mem_iff_eq_mul_leftIdealGenerator L hL).mp hq_mem
  have h2 : q₀ = q₀ * q := (hgen q₀).mp hq₀_mem
  calc
    q = star q := hq.isSelfAdjoint.star_eq.symm
    _ = star (q * q₀) := by rw [← h1]
    _ = star q₀ * star q := star_mul q q₀
    _ = q₀ * q := by rw [hq₀.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
    _ = q₀ := h2.symm

/-- Uniqueness from the $L = A q$ characterization: any $*$-projection $q \in A$ satisfying
$x \in L \iff \exists a \in A,\ x = a q$ equals `Submodule.leftIdealGenerator L hL`. -/
theorem eq_leftIdealGenerator_of_exists_mul {L : Submodule ℂ A}
    (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) {q : A} (hq : IsStarProjection q)
    (hgen : ∀ x : A, x ∈ L ↔ ∃ a : A, x = a * q) :
    q = L.leftIdealGenerator hL := by
  refine eq_leftIdealGenerator_of_isStarProjection hL hq fun x ↦ ?_
  rw [hgen x]
  refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
  rintro ⟨a, rfl⟩
  rw [mul_assoc, hq.isIdempotentElem.eq]

/-- Every left ideal in a finite-dimensional unital complex $C^*$-algebra admits a unique
$*$-projection generating it on the right. -/
theorem existsUnique_isStarProjection_leftIdeal (L : Submodule ℂ A)
    (hL : ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L) :
    ∃! q : A, IsStarProjection q ∧ ∀ x : A, x ∈ L ↔ x = x * q :=
  ⟨L.leftIdealGenerator hL, leftIdealGenerator_spec L hL,
    fun _ hq ↦ eq_leftIdealGenerator_of_isStarProjection hL hq.1 hq.2⟩

end LeftIdealProjection

end Submodule

namespace NonUnitalStarSubalgebra

section HereditaryProjection

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]

/-- The unique $*$-projection $p \in A$ whose corner `hp.corner` equals a given hereditary
$C^*$-subalgebra $B \subseteq A$ in a finite-dimensional unital complex $C^*$-algebra. -/
noncomputable def IsHereditary.cornerProjection {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) : A :=
  hB.associatedLeftIdeal.leftIdealGenerator hB.isClosedLeftIdeal_associatedLeftIdeal.mul_mem

/-- Definitional unfolding of `NonUnitalStarSubalgebra.IsHereditary.cornerProjection`. -/
theorem IsHereditary.cornerProjection_def {B : NonUnitalStarSubalgebra ℂ A} (hB : B.IsHereditary) :
    hB.cornerProjection =
      hB.associatedLeftIdeal.leftIdealGenerator hB.isClosedLeftIdeal_associatedLeftIdeal.mul_mem :=
  rfl

/-- `hB.cornerProjection` is a $*$-projection in $A$. -/
theorem IsHereditary.isStarProjection_cornerProjection {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) : IsStarProjection hB.cornerProjection :=
  Submodule.isStarProjection_leftIdealGenerator _ _

/-- The corner of `hB.cornerProjection` coincides with the hereditary subalgebra $B$. -/
theorem IsHereditary.corner_cornerProjection {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) : hB.isStarProjection_cornerProjection.corner = B := by
  let hp := hB.isStarProjection_cornerProjection
  have hp_mem : hB.cornerProjection ∈ B := by
    have hL := hB.isClosedLeftIdeal_associatedLeftIdeal
    have hq_mem : hB.cornerProjection ∈ hB.associatedLeftIdeal :=
      Submodule.leftIdealGenerator_mem _ _
    have hq_star : star hB.cornerProjection ∈ hB.associatedLeftIdeal := by
      rwa [hp.isSelfAdjoint.star_eq]
    have hsym : hB.cornerProjection ∈ hL.symmetricCore :=
      (hL.mem_symmetricCore_iff).mpr ⟨hq_mem, hq_star⟩
    rwa [hB.symmetricCore_associatedLeftIdeal] at hsym
  ext x
  rw [hp.mem_corner_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hx]
    exact hB.mul_mem_sandwich hp_mem hp_mem x
  · have hsym : x ∈ hB.isClosedLeftIdeal_associatedLeftIdeal.symmetricCore := by
      rwa [hB.symmetricCore_associatedLeftIdeal]
    obtain ⟨hxL, hstarL⟩ := (hB.isClosedLeftIdeal_associatedLeftIdeal.mem_symmetricCore_iff).mp hsym
    have hright : x = x * hB.cornerProjection :=
      (Submodule.mem_iff_eq_mul_leftIdealGenerator _ _).mp hxL
    have hstar_right : star x = star x * hB.cornerProjection :=
      (Submodule.mem_iff_eq_mul_leftIdealGenerator _ _).mp hstarL
    have hleft : x = hB.cornerProjection * x := by
      have hs := congrArg star hstar_right
      simpa only [star_star, star_mul, hp.isSelfAdjoint.star_eq] using hs
    calc
      hB.cornerProjection * x * hB.cornerProjection = x * hB.cornerProjection := by rw [← hleft]
      _ = x := hright.symm

/-- Membership in a hereditary $C^*$-subalgebra $B$ is characterized by compression by
`hB.cornerProjection`: $x \in B \iff p x p = x$. -/
theorem IsHereditary.mem_iff_cornerProjection_mul {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) {x : A} :
    x ∈ B ↔ hB.cornerProjection * x * hB.cornerProjection = x := by
  have hmem := hB.isStarProjection_cornerProjection.mem_corner_iff (x := x)
  rw [hB.corner_cornerProjection] at hmem
  exact hmem

/-- Uniqueness of the corner $*$-projection representing a hereditary $C^*$-subalgebra $B$:
if $p \in A$ is a $*$-projection with `hp.corner = B`, then $p = hB.cornerProjection$. -/
theorem IsHereditary.eq_cornerProjection_of_corner_eq {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) {p : A} (hp : IsStarProjection p) (hcorner : hp.corner = B) :
    p = hB.cornerProjection := by
  let p₀ := hB.cornerProjection
  have hp₀ : IsStarProjection p₀ := hB.isStarProjection_cornerProjection
  have hp_mem : p ∈ B := hcorner ▸ hp.self_mem_corner
  have hp₀_mem : p₀ ∈ hp.corner := by
    rw [hcorner, ← hB.corner_cornerProjection]
    exact hp₀.self_mem_corner
  have h1 : p₀ * p * p₀ = p := (hB.mem_iff_cornerProjection_mul).mp hp_mem
  have h2 : p * p₀ * p = p₀ := hp.mem_corner_iff.mp hp₀_mem
  have hmul₁ : p₀ * p = p := by
    calc
      p₀ * p = p₀ * (p₀ * p * p₀) := by rw [h1]
      _ = (p₀ * p₀) * p * p₀ := by simp only [mul_assoc]
      _ = p₀ * p * p₀ := by rw [hp₀.isIdempotentElem.eq]
      _ = p := h1
  have hmul₂ : p * p₀ = p₀ := by
    calc
      p * p₀ = p * (p * p₀ * p) := by rw [h2]
      _ = (p * p) * p₀ * p := by simp only [mul_assoc]
      _ = p * p₀ * p := by rw [hp.isIdempotentElem.eq]
      _ = p₀ := h2
  calc
    p = p₀ * p := hmul₁.symm
    _ = star p₀ * star p := by rw [hp₀.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq]
    _ = star (p * p₀) := (star_mul p p₀).symm
    _ = star p₀ := by rw [hmul₂]
    _ = p₀ := hp₀.isSelfAdjoint.star_eq

/-- Every hereditary $C^*$-subalgebra of a finite-dimensional unital complex $C^*$-algebra is
uniquely of the form `hp.corner` ($p A p$) for a unique $*$-projection $p \in A$. -/
theorem IsHereditary.existsUnique_isStarProjection_corner_eq {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) :
    ∃! p : A, ∃ hp : IsStarProjection p, hp.corner = B :=
  ⟨hB.cornerProjection, ⟨hB.isStarProjection_cornerProjection, hB.corner_cornerProjection⟩,
    fun _ ⟨hp, hc⟩ ↦ hB.eq_cornerProjection_of_corner_eq hp hc⟩

end HereditaryProjection

end NonUnitalStarSubalgebra

/-! ### Positive Weak-* Functionals, Faithfulness, and Left Null Ideals -/

namespace WeakDual

section PositiveAndFaithful

variable {A : Type*}

/-- A continuous linear functional $\omega : \mathrm{WeakDual}\ \mathbb{C}\ A$ is *positive* if
$\omega(a) \ge 0$ (in the complex order) for every $a \ge 0$ in $A$. -/
def IsPositive [NonUnitalCStarAlgebra A] [PartialOrder A] (ω : WeakDual ℂ A) : Prop :=
  ∀ a : A, 0 ≤ a → 0 ≤ ω a

/-- Definitional unfolding of `WeakDual.IsPositive`. -/
theorem isPositive_def [NonUnitalCStarAlgebra A] [PartialOrder A] (ω : WeakDual ℂ A) :
    ω.IsPositive = (∀ a : A, 0 ≤ a → 0 ≤ ω a) := rfl

/-- Characterization of `WeakDual.IsPositive`. -/
@[simp, grind =]
theorem isPositive_iff [NonUnitalCStarAlgebra A] [PartialOrder A] {ω : WeakDual ℂ A} :
    ω.IsPositive ↔ ∀ a : A, 0 ≤ a → 0 ≤ ω a := Iff.rfl

/-- Applying a positive functional to a nonnegative element yields a nonnegative complex number. -/
theorem IsPositive.apply_nonneg [NonUnitalCStarAlgebra A] [PartialOrder A]
    {ω : WeakDual ℂ A} (hω : ω.IsPositive) {a : A} (ha : 0 ≤ a) : 0 ≤ ω a :=
  hω a ha

/-- Every state in `TauCeti.stateSpace A` is positive. -/
theorem isPositive_of_mem_stateSpace [NonUnitalCStarAlgebra A] [PartialOrder A]
    {ω : WeakDual ℂ A} (hω : ω ∈ TauCeti.stateSpace A) : ω.IsPositive :=
  fun _ ha ↦ TauCeti.map_nonneg_of_mem_stateSpace hω ha

/-- The sum of two positive functionals is positive. -/
theorem IsPositive.add [NonUnitalCStarAlgebra A] [PartialOrder A]
    {ω₁ ω₂ : WeakDual ℂ A} (h₁ : ω₁.IsPositive) (h₂ : ω₂.IsPositive) :
    (ω₁ + ω₂).IsPositive := fun a ha ↦ by
  change 0 ≤ ω₁ a + ω₂ a
  exact add_nonneg (h₁ a ha) (h₂ a ha)

/-- Scaling a positive functional by a nonnegative real scalar preserves positivity. -/
theorem IsPositive.smul_real [NonUnitalCStarAlgebra A] [PartialOrder A]
    {ω : WeakDual ℂ A} (hω : ω.IsPositive) {c : ℝ} (hc : 0 ≤ c) :
    (c • ω).IsPositive := fun a ha ↦ by
  change 0 ≤ (c : ℝ) • ω a
  rw [Complex.real_smul]
  exact mul_nonneg (Complex.zero_le_real.mpr hc) (hω a ha)

/-- A continuous linear functional $\omega : \mathrm{WeakDual}\ \mathbb{C}\ A$ is *faithful* if
$\omega(x^* x) = 0$ implies $x = 0$. -/
def IsFaithful [NonUnitalCStarAlgebra A] (ω : WeakDual ℂ A) : Prop :=
  ∀ x : A, ω (star x * x) = 0 → x = 0

/-- Definitional unfolding of `WeakDual.IsFaithful`. -/
theorem isFaithful_def [NonUnitalCStarAlgebra A] (ω : WeakDual ℂ A) :
    ω.IsFaithful = (∀ x : A, ω (star x * x) = 0 → x = 0) := rfl

/-- Characterization of `WeakDual.IsFaithful`. -/
@[simp, grind =]
theorem isFaithful_iff [NonUnitalCStarAlgebra A] {ω : WeakDual ℂ A} :
    ω.IsFaithful ↔ ∀ x : A, ω (star x * x) = 0 → x = 0 := Iff.rfl

section StarOrdered

variable [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Positive functionals are $*$-preserving: $\omega(x^*) = \overline{\omega(x)}$. -/
theorem IsPositive.map_star {ω : WeakDual ℂ A} (hω : ω.IsPositive) (x : A) :
    ω (star x) = star (ω x) := by
  simpa only [toPositiveLinearMap_apply ω hω] using
    StarHomClass.map_star (toPositiveLinearMap ω hω) x

/-- **Cauchy--Schwarz inequality** for positive weak-$*$ functionals:
$\|\omega(y^* z)\|^2 \le \mathrm{Re}\,\omega(y^* y) \cdot \mathrm{Re}\,\omega(z^* z)$. -/
theorem IsPositive.norm_map_star_mul_sq_le {ω : WeakDual ℂ A} (hω : ω.IsPositive) (y z : A) :
    ‖ω (star y * z)‖ ^ 2 ≤ (ω (star y * y)).re * (ω (star z * z)).re := by
  have hy_nn : 0 ≤ ω (star y * y) := hω _ (star_mul_self_nonneg y)
  have hz_nn : 0 ≤ ω (star z * z) := hω _ (star_mul_self_nonneg z)
  have hy_re : ‖ω (star y * y)‖ = (ω (star y * y)).re :=
    (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hy_nn)).symm
  have hz_re : ‖ω (star z * z)‖ = (ω (star z * z)).re :=
    (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hz_nn)).symm
  rw [← hy_re, ← hz_re]
  simpa only [toPositiveLinearMap_apply ω hω] using
    PositiveLinearMap.norm_map_star_mul_sq_le (toPositiveLinearMap ω hω) y z

/-- A positive functional $\omega$ is faithful if and only if $\mathrm{Re}\,\omega(a) > 0$ for
every nonzero $a \in A_+$. -/
theorem isFaithful_iff_forall_nonneg_re_pos {ω : WeakDual ℂ A} (hω : ω.IsPositive) :
    ω.IsFaithful ↔ ∀ a : A, 0 ≤ a → a ≠ 0 → 0 < (ω a).re := by
  refine ⟨fun hfaith a ha hane ↦ ?_, fun hpos x hx ↦ ?_⟩
  · have ha_nn : 0 ≤ ω a := hω a ha
    have hne : ω a ≠ 0 := by
      intro h0
      obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
      have hb0 : b = 0 := hfaith b (hb.symm ▸ h0)
      exact hane (by rw [hb, hb0, star_zero, mul_zero])
    have hre_nn : 0 ≤ (ω a).re := (Complex.nonneg_iff.mp ha_nn).1
    have him0 : (ω a).im = 0 := (Complex.nonneg_iff.mp ha_nn).2.symm
    refine lt_of_le_of_ne hre_nn fun hre0 ↦ hne ?_
    exact Complex.ext hre0.symm him0
  · by_contra hx0
    have hxx : star x * x ≠ 0 := fun h0 ↦ hx0 (star_mul_self_eq_zero.mp h0)
    have hpos_xx := hpos (star x * x) (star_mul_self_nonneg x) hxx
    rw [hx, Complex.zero_re] at hpos_xx
    exact lt_irrefl 0 hpos_xx

/-- A positive functional $\omega$ is faithful if and only if $\omega(a) > 0$ (in the complex
order) for every nonzero $a \in A_+$. -/
theorem isFaithful_iff_forall_nonneg_pos {ω : WeakDual ℂ A} (hω : ω.IsPositive) :
    ω.IsFaithful ↔ ∀ a : A, 0 ≤ a → a ≠ 0 → 0 < ω a := by
  rw [isFaithful_iff_forall_nonneg_re_pos hω]
  refine forall_congr' fun a ↦ forall_congr' fun ha ↦ forall_congr' fun _ ↦ ?_
  have him : 0 = (ω a).im := (Complex.nonneg_iff.mp (hω a ha)).2
  exact ⟨fun h ↦ Complex.lt_def.mpr ⟨h, him⟩, fun h ↦ (Complex.lt_def.mp h).1⟩

/-- The *left null ideal* $N_\omega = \{x \in A : \omega(x^* x) = 0\}$ of a positive functional
$\omega$. -/
def leftNullIdeal (ω : WeakDual ℂ A) (hω : ω.IsPositive) : Submodule ℂ A where
  carrier := {x : A | ω (star x * x) = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hxy : ω (star x * y) = 0 := by
      have hcs := hω.norm_map_star_mul_sq_le x y
      rw [hx, hy, Complex.zero_re, mul_zero] at hcs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
    have hyx : ω (star y * x) = 0 := by
      have hcs := hω.norm_map_star_mul_sq_le y x
      rw [hx, hy, Complex.zero_re, mul_zero] at hcs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
    have hexp : star (x + y) * (x + y) =
        star x * x + star x * y + star y * x + star y * y := by
      rw [star_add, add_mul, mul_add, mul_add, ← add_assoc]
    change ω (star (x + y) * (x + y)) = 0
    rw [hexp, map_add, map_add, map_add, hx, hxy, hyx, hy, add_zero, add_zero, add_zero]
  smul_mem' c {x} hx := by
    change ω (star (c • x) * (c • x)) = 0
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, hx, smul_zero]

/-- Underlying set of `WeakDual.leftNullIdeal`. -/
@[simp]
theorem coe_leftNullIdeal (ω : WeakDual ℂ A) (hω : ω.IsPositive) :
    (ω.leftNullIdeal hω : Set A) = {x : A | ω (star x * x) = 0} := rfl

/-- Membership characterization of `WeakDual.leftNullIdeal`:
$x \in N_\omega \iff \omega(x^* x) = 0$. -/
@[simp, grind =]
theorem mem_leftNullIdeal_iff {ω : WeakDual ℂ A} (hω : ω.IsPositive) {x : A} :
    x ∈ ω.leftNullIdeal hω ↔ ω (star x * x) = 0 := Iff.rfl

/-- Every positive functional vanishes on its left null ideal $N_\omega$. -/
theorem IsPositive.apply_eq_zero_of_mem_leftNullIdeal {ω : WeakDual ℂ A} (hω : ω.IsPositive)
    {x : A} (hx : x ∈ ω.leftNullIdeal hω) : ω x = 0 := by
  have hle := norm_apply_sq_le_mul_of_map_nonneg hω x
  have hxx : ω (star x * x) = 0 := (mem_leftNullIdeal_iff hω).mp hx
  rw [hxx, norm_zero, mul_zero] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- The left null ideal $N_\omega$ of any positive functional $\omega$ is a closed left ideal of
$A$. -/
theorem isClosedLeftIdeal_leftNullIdeal (ω : WeakDual ℂ A) (hω : ω.IsPositive) :
    (ω.leftNullIdeal hω).IsClosedLeftIdeal := by
  refine ⟨?_, fun a x hx ↦ ?_⟩
  · rw [coe_leftNullIdeal]
    exact isClosed_eq
      ((toStrongDual ω).continuous.comp (continuous_star.mul continuous_id)) continuous_const
  · rw [mem_leftNullIdeal_iff] at hx ⊢
    have hcs := hω.norm_map_star_mul_sq_le (star a * a * x) x
    have hmul : star (star a * a * x) * x = star (a * x) * (a * x) := by
      simp only [star_mul, star_star, mul_assoc]
    rw [hmul, hx, Complex.zero_re, mul_zero] at hcs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))

end StarOrdered

end PositiveAndFaithful

/-! ### Support Projections in Finite Dimension -/

section SupportProjection

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- The **support projection** $p_\omega = 1 - q_\omega \in \mathcal{P}(A)$ of a positive linear
functional $\omega$ on a finite-dimensional unital complex $C^*$-algebra $A$, where $q_\omega$
is the unique $*$-projection generating the left null ideal $N_\omega = A q_\omega$. -/
noncomputable def supportProjection (ω : WeakDual ℂ A) (hω : ω.IsPositive) : A :=
  1 - (ω.leftNullIdeal hω).leftIdealGenerator (isClosedLeftIdeal_leftNullIdeal ω hω).mul_mem

/-- Definitional unfolding of `WeakDual.supportProjection`. -/
theorem supportProjection_def (ω : WeakDual ℂ A) (hω : ω.IsPositive) :
    ω.supportProjection hω =
      1 - (ω.leftNullIdeal hω).leftIdealGenerator
        (isClosedLeftIdeal_leftNullIdeal ω hω).mul_mem := rfl

/-- The support projection `ω.supportProjection hω` is a $*$-projection in $A$. -/
theorem isStarProjection_supportProjection (ω : WeakDual ℂ A) (hω : ω.IsPositive) :
    IsStarProjection (ω.supportProjection hω) :=
  (Submodule.isStarProjection_leftIdealGenerator _ _).one_sub

/-- The complementary projection $1 - p_\omega$ belongs to the left null ideal $N_\omega$. -/
theorem one_sub_supportProjection_mem_leftNullIdeal (ω : WeakDual ℂ A) (hω : ω.IsPositive) :
    1 - ω.supportProjection hω ∈ ω.leftNullIdeal hω := by
  have heq : 1 - ω.supportProjection hω =
      (ω.leftNullIdeal hω).leftIdealGenerator (isClosedLeftIdeal_leftNullIdeal ω hω).mul_mem :=
    sub_sub_cancel 1 _
  rw [heq]
  exact Submodule.leftIdealGenerator_mem _ _

/-- For every $x \in A$, $\omega(x (1 - p_\omega)) = 0$. -/
@[simp]
theorem apply_mul_one_sub_supportProjection (ω : WeakDual ℂ A) (hω : ω.IsPositive) (x : A) :
    ω (x * (1 - ω.supportProjection hω)) = 0 := by
  refine hω.apply_eq_zero_of_mem_leftNullIdeal ?_
  exact (isClosedLeftIdeal_leftNullIdeal ω hω).mul_mem x
    (one_sub_supportProjection_mem_leftNullIdeal ω hω)

/-- For every $x \in A$, $\omega((1 - p_\omega) x) = 0$. -/
@[simp]
theorem apply_one_sub_supportProjection_mul (ω : WeakDual ℂ A) (hω : ω.IsPositive) (x : A) :
    ω ((1 - ω.supportProjection hω) * x) = 0 := by
  have hp := isStarProjection_supportProjection ω hω
  have hstar : star (star x * (1 - ω.supportProjection hω)) =
      (1 - ω.supportProjection hω) * x := by
    rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq, star_star]
  rw [← hstar, hω.map_star, apply_mul_one_sub_supportProjection, star_zero]

/-- For every $x \in A$, $\omega(x p_\omega) = \omega(x)$. -/
@[simp]
theorem apply_mul_supportProjection (ω : WeakDual ℂ A) (hω : ω.IsPositive) (x : A) :
    ω (x * ω.supportProjection hω) = ω x := by
  have hsplit : x * ω.supportProjection hω + x * (1 - ω.supportProjection hω) = x := by
    rw [← mul_add, add_sub_cancel, mul_one]
  have h := congrArg ω hsplit
  rw [map_add, apply_mul_one_sub_supportProjection, add_zero] at h
  exact h

/-- For every $x \in A$, $\omega(p_\omega x) = \omega(x)$. -/
@[simp]
theorem apply_supportProjection_mul (ω : WeakDual ℂ A) (hω : ω.IsPositive) (x : A) :
    ω (ω.supportProjection hω * x) = ω x := by
  have hsplit : ω.supportProjection hω * x + (1 - ω.supportProjection hω) * x = x := by
    rw [← add_mul, add_sub_cancel, one_mul]
  have h := congrArg ω hsplit
  rw [map_add, apply_one_sub_supportProjection_mul, add_zero] at h
  exact h

/-- For every $x \in A$, $\omega(p_\omega x p_\omega) = \omega(x)$. -/
theorem apply_supportProjection_mul_supportProjection (ω : WeakDual ℂ A) (hω : ω.IsPositive)
    (x : A) :
    ω (ω.supportProjection hω * x * ω.supportProjection hω) = ω x := by
  rw [apply_mul_supportProjection, apply_supportProjection_mul]

/-- Characterization of the left null kernel via the support projection:
$\omega(x^* x) = 0 \iff x p_\omega = 0$. -/
theorem apply_star_mul_self_eq_zero_iff (ω : WeakDual ℂ A) (hω : ω.IsPositive) (x : A) :
    ω (star x * x) = 0 ↔ x * ω.supportProjection hω = 0 := by
  rw [← mem_leftNullIdeal_iff hω, Submodule.mem_iff_mul_one_sub_leftIdealGenerator _
    (isClosedLeftIdeal_leftNullIdeal ω hω).mul_mem]
  have hsub : 1 - (ω.leftNullIdeal hω).leftIdealGenerator
      (isClosedLeftIdeal_leftNullIdeal ω hω).mul_mem = ω.supportProjection hω := rfl
  rw [hsub]

/-- Symmetric form of the left null kernel characterization:
$\omega(x^* x) = 0 \iff p_\omega x^* = 0$. -/
theorem apply_star_mul_self_eq_zero_iff_supportProjection_mul_star (ω : WeakDual ℂ A)
    (hω : ω.IsPositive) (x : A) :
    ω (star x * x) = 0 ↔ ω.supportProjection hω * star x = 0 := by
  rw [apply_star_mul_self_eq_zero_iff ω hω x]
  have hp := isStarProjection_supportProjection ω hω
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [star_mul, hp.isSelfAdjoint.star_eq, star_zero] using congrArg star h
  · simpa only [star_mul, hp.isSelfAdjoint.star_eq, star_star, star_zero] using congrArg star h

/-- Faithfulness on the support corner (complex order): for every nonzero positive element
$a \in (p_\omega A p_\omega)_+$, $\omega(a) > 0$. -/
theorem apply_pos_of_mem_corner_supportProjection (ω : WeakDual ℂ A) (hω : ω.IsPositive)
    {a : A} (ha_mem : a ∈ (isStarProjection_supportProjection ω hω).corner)
    (ha0 : 0 ≤ a) (hane : a ≠ 0) : 0 < ω a := by
  have hp := isStarProjection_supportProjection ω hω
  have hne0 : ω a ≠ 0 := by
    intro h0
    obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha0
    have hbp : b * ω.supportProjection hω = 0 :=
      (apply_star_mul_self_eq_zero_iff ω hω b).mp (hb.symm ▸ h0)
    have hpbs : ω.supportProjection hω * star b = 0 := by
      simpa only [star_mul, hp.isSelfAdjoint.star_eq, star_zero] using congrArg star hbp
    have hcorner : ω.supportProjection hω * a * ω.supportProjection hω = a :=
      hp.mem_corner_iff.mp ha_mem
    apply hane
    calc
      a = ω.supportProjection hω * (star b * b) * ω.supportProjection hω := by rw [← hcorner, ← hb]
      _ = (ω.supportProjection hω * star b) * (b * ω.supportProjection hω) := by
          simp only [mul_assoc]
      _ = 0 := by rw [hpbs, hbp, mul_zero]
  exact lt_of_le_of_ne (hω a ha0) hne0.symm

/-- Faithfulness on the support corner (real part): for every nonzero positive element
$a \in (p_\omega A p_\omega)_+$, $\mathrm{Re}\,\omega(a) > 0$. -/
theorem re_apply_pos_of_mem_corner_supportProjection (ω : WeakDual ℂ A) (hω : ω.IsPositive)
    {a : A} (ha_mem : a ∈ (isStarProjection_supportProjection ω hω).corner)
    (ha0 : 0 ≤ a) (hane : a ≠ 0) : 0 < (ω a).re :=
  (Complex.lt_def.mp (apply_pos_of_mem_corner_supportProjection ω hω ha_mem ha0 hane)).1

/-- A positive functional $\omega$ is faithful on $A$ if and only if $p_\omega = 1$. -/
theorem isFaithful_iff_supportProjection_eq_one (ω : WeakDual ℂ A) (hω : ω.IsPositive) :
    ω.IsFaithful ↔ ω.supportProjection hω = 1 := by
  refine ⟨fun hfaith ↦ ?_, fun hp1 x hx ↦ ?_⟩
  · have hmem := one_sub_supportProjection_mem_leftNullIdeal ω hω
    have hq0 : 1 - ω.supportProjection hω = 0 := hfaith _ ((mem_leftNullIdeal_iff hω).mp hmem)
    exact (sub_eq_zero.mp hq0).symm
  · have hxp : x * ω.supportProjection hω = 0 :=
      (apply_star_mul_self_eq_zero_iff ω hω x).mp hx
    rwa [hp1, mul_one] at hxp

/-- Evaluating a positive functional $\omega$ at its support projection gives $\omega(1)$. -/
theorem apply_supportProjection_eq_map_one (ω : WeakDual ℂ A) (hω : ω.IsPositive) :
    ω (ω.supportProjection hω) = ω 1 := by
  simpa only [one_mul] using apply_mul_supportProjection ω hω 1

/-- Every state $\omega \in S(A)$ evaluates to $1$ on its support projection. -/
@[simp]
theorem apply_supportProjection_eq_one {ω : WeakDual ℂ A} (hωs : ω ∈ TauCeti.stateSpace A) :
    ω (ω.supportProjection (isPositive_of_mem_stateSpace hωs)) = 1 := by
  rw [apply_supportProjection_eq_map_one, TauCeti.map_one_of_mem_stateSpace hωs]

/-- For a state $\omega \in S(A)$ and any $*$-projection $q \in A$, $\omega(q) = 1$ if and only if
$p_\omega \le q$. -/
theorem apply_eq_one_iff_supportProjection_le {ω : WeakDual ℂ A}
    (hωs : ω ∈ TauCeti.stateSpace A) {q : A} (hq : IsStarProjection q) :
    ω q = 1 ↔ ω.supportProjection (isPositive_of_mem_stateSpace hωs) ≤ q := by
  let hω := isPositive_of_mem_stateSpace hωs
  let p := ω.supportProjection hω
  have hp : IsStarProjection p := isStarProjection_supportProjection ω hω
  have h1q_sq : star (1 - q) * (1 - q) = 1 - q := by
    rw [hq.one_sub.isSelfAdjoint.star_eq, hq.one_sub.isIdempotentElem.eq]
  have hω1 : ω 1 = 1 := TauCeti.map_one_of_mem_stateSpace hωs
  calc
    ω q = 1 ↔ ω (1 - q) = 0 := by rw [map_sub, hω1, sub_eq_zero, eq_comm]
    _ ↔ ω (star (1 - q) * (1 - q)) = 0 := by rw [h1q_sq]
    _ ↔ (1 - q) * p = 0 := apply_star_mul_self_eq_zero_iff ω hω (1 - q)
    _ ↔ p * (1 - q) = 0 := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.one_sub.isSelfAdjoint.star_eq,
            star_zero] using congrArg star h
        · simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.one_sub.isSelfAdjoint.star_eq,
            star_zero] using congrArg star h
    _ ↔ p * q = p := by rw [mul_sub, mul_one, sub_eq_zero, eq_comm]
    _ ↔ p ≤ q := (hp.le_iff_mul_eq_left hq).symm

/-- For a state $\omega \in S(A)$ and any $*$-projection $q \in A$, $\omega(q) = 1$ if and only if
$p_\omega q = p_\omega$. -/
theorem apply_eq_one_iff_supportProjection_mul_eq {ω : WeakDual ℂ A}
    (hωs : ω ∈ TauCeti.stateSpace A) {q : A} (hq : IsStarProjection q) :
    ω q = 1 ↔
      ω.supportProjection (isPositive_of_mem_stateSpace hωs) * q =
        ω.supportProjection (isPositive_of_mem_stateSpace hωs) := by
  rw [apply_eq_one_iff_supportProjection_le hωs hq]
  exact (isStarProjection_supportProjection ω _).le_iff_mul_eq_left hq

end SupportProjection

end WeakDual

/-! ### Existence of Faithful States in Finite Dimension -/

namespace CStarAlgebra

section FaithfulStateExistence

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every nontrivial finite-dimensional unital complex $C^*$-algebra admits a faithful state
$\varphi \in S(A)$. -/
theorem exists_isFaithful_mem_stateSpace [Nontrivial A] [FiniteDimensional ℂ A] :
    ∃ φ ∈ TauCeti.stateSpace A, φ.IsFaithful := by
  have hproper : ProperSpace A := FiniteDimensional.proper ℂ A
  let K : Set A := Metric.sphere (0 : A) 1
  have hK_compact : IsCompact K := isCompact_sphere (0 : A) 1
  have h1_mem : (1 : A) ∈ K := by simp [K]
  let U : WeakDual ℂ A → Set A := fun ψ ↦ {x : A | 0 < (ψ (star x * x)).re}
  have hU_open : ∀ ψ : WeakDual ℂ A, IsOpen (U ψ) := fun ψ ↦
    isOpen_lt continuous_const <|
      Complex.continuous_re.comp <|
        (WeakDual.toStrongDual ψ).continuous.comp (continuous_star.mul continuous_id)
  have hcover : K ⊆ ⋃ ψ ∈ TauCeti.stateSpace A, U ψ := by
    intro x hx
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
    obtain ⟨ψ, hψ_state, hψ_val⟩ := TauCeti.exists_mem_stateSpace_star_mul_self hx_ne
    refine Set.mem_iUnion₂.mpr ⟨ψ, hψ_state, ?_⟩
    change 0 < (ψ (star x * x)).re
    simp [hψ_val, hx_norm]
  obtain ⟨s, hs_sub, hs_fin, hs_cover⟩ := hK_compact.elim_finite_subcover_image
    (fun ψ _ ↦ hU_open ψ) hcover
  let t : Finset (WeakDual ℂ A) := hs_fin.toFinset
  have ht_sub : ∀ ψ ∈ t, ψ ∈ TauCeti.stateSpace A := fun ψ hψ ↦
    hs_sub (hs_fin.mem_toFinset.mp hψ)
  have ht_cover : K ⊆ ⋃ ψ ∈ t, U ψ := by
    intro x hx
    obtain ⟨ψ, hψs, hψx⟩ := Set.mem_iUnion₂.mp (hs_cover hx)
    exact Set.mem_iUnion₂.mpr ⟨ψ, hs_fin.mem_toFinset.mpr hψs, hψx⟩
  have ht_ne : t.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    have hmem := ht_cover h1_mem
    simp [h0] at hmem
  let n : ℝ := (t.card : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr ht_ne.card_pos
  let φ : WeakDual ℂ A := n⁻¹ • ∑ ψ ∈ t, ψ
  have hsum_apply : ∀ (u : Finset (WeakDual ℂ A)) (z : A), (∑ ψ ∈ u, ψ) z = ∑ ψ ∈ u, ψ z := by
    intro u z
    induction u using Finset.cons_induction with
    | empty => rfl
    | cons ψ u _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change ψ z + (∑ w ∈ u, w) z = ψ z + ∑ w ∈ u, w z
        rw [ih]
  have hφ_apply : ∀ z : A, φ z = ((n⁻¹ : ℝ) : ℂ) * ∑ ψ ∈ t, ψ z := fun z ↦ by
    change n⁻¹ • (∑ ψ ∈ t, ψ) z = _
    rw [Complex.real_smul, hsum_apply]
  have hφ_state : φ ∈ TauCeti.stateSpace A := by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · rw [hφ_apply]
      refine mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hn_pos.le)) ?_
      exact Finset.sum_nonneg fun ψ hψ ↦
        TauCeti.map_nonneg_of_mem_stateSpace (ht_sub ψ hψ) ha
    · rw [hφ_apply]
      have hsum1 : (∑ ψ ∈ t, ψ 1) = (t.card : ℂ) := by
        calc
          ∑ ψ ∈ t, ψ 1 = ∑ _ψ ∈ t, (1 : ℂ) :=
            Finset.sum_congr rfl fun ψ hψ ↦ TauCeti.map_one_of_mem_stateSpace (ht_sub ψ hψ)
          _ = (t.card : ℂ) := by simp
      rw [hsum1, Complex.ofReal_inv]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn_pos.ne')
  refine ⟨φ, hφ_state, fun x hx ↦ ?_⟩
  by_contra hx_ne
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let y : A := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hy_mem : y ∈ K := by
    simp [K, y, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨ψ₀, hψ₀, hψ₀_pos⟩ := Set.mem_iUnion₂.mp (ht_cover hy_mem)
  have hy_sum_pos : 0 < (∑ ψ ∈ t, ψ (star y * y)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_pos' (fun ψ hψ ↦ ?_) ⟨ψ₀, hψ₀, hψ₀_pos⟩
    exact (Complex.nonneg_iff.mp
      (TauCeti.map_nonneg_of_mem_stateSpace (ht_sub ψ hψ) (star_mul_self_nonneg y))).1
  have hy_φ_pos : 0 < (φ (star y * y)).re := by
    rw [hφ_apply, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr hn_pos) hy_sum_pos
  have hy_φ_zero : φ (star y * y) = 0 := by
    have hmul : star y * y = (((‖x‖⁻¹ : ℝ) : ℂ) * ((‖x‖⁻¹ : ℝ) : ℂ)) • (star x * x) := by
      simp only [y, star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
        mul_smul_comm, smul_smul]
    rw [hmul, map_smul, hx, smul_zero]
  rw [hy_φ_zero, Complex.zero_re] at hy_φ_pos
  exact lt_irrefl 0 hy_φ_pos

end FaithfulStateExistence

end CStarAlgebra

/-! ### Vector Functionals and Non-Abelian Benchmark Witnesses -/

namespace WeakDual

section VectorFunctional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The vector functional $T \mapsto \langle \xi, T \xi \rangle$ on $\mathcal{B}(H)$ as an element
of $\mathrm{WeakDual}\ \mathbb{C}\ \mathcal{B}(H)$. -/
noncomputable def vectorFunctional (ξ : H) : WeakDual ℂ (H →L[ℂ] H) :=
  StrongDual.toWeakDual ((innerSL ℂ ξ).comp (ContinuousLinearMap.apply ℂ H ξ))

/-- Definitional unfolding of `WeakDual.vectorFunctional`. -/
theorem vectorFunctional_def (ξ : H) :
    vectorFunctional ξ =
      StrongDual.toWeakDual ((innerSL ℂ ξ).comp (ContinuousLinearMap.apply ℂ H ξ)) := rfl

/-- Evaluation formula for `WeakDual.vectorFunctional`. -/
@[simp, grind =]
theorem vectorFunctional_apply (ξ : H) (T : H →L[ℂ] H) :
    vectorFunctional ξ T = ⟪ξ, T ξ⟫_ℂ := rfl

/-- Every vector functional on $\mathcal{B}(H)$ is positive. -/
theorem isPositive_vectorFunctional [CompleteSpace H] (ξ : H) :
    (vectorFunctional ξ).IsPositive := by
  intro T hT
  rw [vectorFunctional_apply]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).inner_nonneg_right ξ

/-- Every unit vector $\xi \in H$ induces a vector state $\omega_\xi \in S(\mathcal{B}(H))$. -/
theorem vectorFunctional_mem_stateSpace [CompleteSpace H] {ξ : H} (hξ : ‖ξ‖ = 1) :
    vectorFunctional ξ ∈ TauCeti.stateSpace (H →L[ℂ] H) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨isPositive_vectorFunctional ξ, ?_⟩
  simp [vectorFunctional_apply, inner_self_eq_norm_sq_to_K, hξ]

end VectorFunctional

end WeakDual

namespace CStarAlgebra

section BenchmarkWitnesses

private lemma norm_euclideanSingle (i : Fin 2) :
    ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 i

private lemma inner_euclideanSingle_zero_one :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ), EuclideanSpace.single (1 : Fin 2) (1 : ℂ)⟫_ℂ =
      0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)

private lemma euclideanSingle_zero_ne_zero :
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ≠ 0 := by
  intro h0
  have hn := norm_euclideanSingle 0
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

private lemma euclideanFinTwo_decomp (v : EuclideanSpace ℂ (Fin 2)) :
    v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  ext i
  fin_cases i <;> simp

/-- Non-abelian witness: the finite-dimensional $C^*$-algebra $\mathcal{B}(\mathbb{C}^2)$ is
genuinely noncommutative. -/
theorem noncomm_euclideanFinTwo_clm :
    ∃ a b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), a * b ≠ b * a := by
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  let a := InnerProductSpace.rankOne ℂ e₀ e₀
  let b := InnerProductSpace.rankOne ℂ e₀ e₁
  refine ⟨a, b, fun hab ↦ ?_⟩
  have heval := congrArg
    (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T e₁) hab
  have h1 : (a * b) e₁ = e₀ := by
    change a (b e₁) = e₀
    simp [a, b, InnerProductSpace.rankOne_apply, norm_euclideanSingle 0, norm_euclideanSingle 1,
      inner_self_eq_norm_sq_to_K, e₀, e₁]
  have h2 : (b * a) e₁ = 0 := by
    change b (a e₁) = 0
    simp [a, b, InnerProductSpace.rankOne_apply, inner_euclideanSingle_zero_one, e₀, e₁]
  rw [h1, h2] at heval
  exact euclideanSingle_zero_ne_zero heval

/-- Pure vector state witness on the non-abelian finite-dimensional $C^*$-algebra
$\mathcal{B}(\mathbb{C}^2)$: the vector state $\omega_0(T) = \langle e_0, T e_0 \rangle$ has
rank-one support projection $e_0 \langle e_0, \cdot \rangle$, strictly neither $0$ nor $1$, and is
not faithful. -/
theorem supportProjection_vectorFunctional_finTwo_single_zero :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    let ω₀ : WeakDual ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      WeakDual.vectorFunctional e₀
    ∃ hω₀ : ω₀ ∈ TauCeti.stateSpace (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ω₀.supportProjection (WeakDual.isPositive_of_mem_stateSpace hω₀) =
        InnerProductSpace.rankOne ℂ e₀ e₀ ∧
      ω₀.supportProjection (WeakDual.isPositive_of_mem_stateSpace hω₀) ≠ 0 ∧
      ω₀.supportProjection (WeakDual.isPositive_of_mem_stateSpace hω₀) ≠ 1 ∧
      ¬ ω₀.IsFaithful := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  let ω₀ := WeakDual.vectorFunctional e₀
  have hω₀ : ω₀ ∈ TauCeti.stateSpace (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    WeakDual.vectorFunctional_mem_stateSpace (norm_euclideanSingle 0)
  have hpos := WeakDual.isPositive_of_mem_stateSpace hω₀
  let P₀ := InnerProductSpace.rankOne ℂ e₀ e₀
  have hP₀ : IsStarProjection P₀ :=
    InnerProductSpace.isStarProjection_rankOne_self (norm_euclideanSingle 0)
  have hgen : ∀ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T ∈ ω₀.leftNullIdeal hpos ↔ T = T * (1 - P₀) := by
    intro T
    rw [WeakDual.mem_leftNullIdeal_iff, WeakDual.vectorFunctional_apply]
    have hnorm : ω₀ (star T * T) = ((‖T e₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [WeakDual.vectorFunctional_apply, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hzero : ⟪e₀, (star T * T) e₀⟫_ℂ = 0 ↔ T e₀ = 0 := by
      change ω₀ (star T * T) = 0 ↔ T e₀ = 0
      rw [hnorm, Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero]
    have hprod : T * P₀ = 0 ↔ T e₀ = 0 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have he := congrArg
          (fun S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ S e₀) h
        rw [mul_apply_eq_comp, zero_apply] at he
        dsimp only [P₀] at he
        rw [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, norm_euclideanSingle 0]
          at he
        simpa using he
      · ext1 v
        change T (P₀ v) = 0
        simp [P₀, InnerProductSpace.rankOne_apply, map_smul, h]
    rw [hzero, ← hprod, mul_sub, mul_one, eq_comm (a := T), sub_eq_self]
  have hq_eq : (ω₀.leftNullIdeal hpos).leftIdealGenerator
      (WeakDual.isClosedLeftIdeal_leftNullIdeal ω₀ hpos).mul_mem = 1 - P₀ :=
    (Submodule.eq_leftIdealGenerator_of_isStarProjection _ hP₀.one_sub hgen).symm
  have hp_eq : ω₀.supportProjection hpos = P₀ := by
    rw [WeakDual.supportProjection_def, hq_eq, sub_sub_cancel]
  have hP₀_e1 : P₀ e₁ ≠ e₁ := by
    intro he
    simp only [P₀, InnerProductSpace.rankOne_apply] at he
    have he' : (0 : ℂ) • e₀ = e₁ := by
      simpa [e₀, e₁, inner_euclideanSingle_zero_one] using he
    rw [zero_smul] at he'
    have hn := norm_euclideanSingle 1
    dsimp only [e₁] at he'
    rw [← he', norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨hω₀, hp_eq, fun h0 ↦ ?_, fun h1 ↦ ?_, fun hfaith ↦ ?_⟩
  · rw [hp_eq] at h0
    have he := congrArg
      (fun S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ S e₀) h0
    have he0 : e₀ = 0 := by
      simpa [P₀, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K,
        norm_euclideanSingle 0] using he
    exact euclideanSingle_zero_ne_zero he0
  · rw [hp_eq] at h1
    have he := congrArg
      (fun S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ S e₁) h1
    exact hP₀_e1 (by simpa using he)
  · have hp1 := (WeakDual.isFaithful_iff_supportProjection_eq_one ω₀ hpos).mp hfaith
    rw [hp_eq] at hp1
    have he := congrArg
      (fun S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ S e₁) hp1
    exact hP₀_e1 (by simpa using he)

/-- Faithful tracial state witness on the non-abelian finite-dimensional $C^*$-algebra
$\mathcal{B}(\mathbb{C}^2)$: the normalized trace $\varphi_0 = \frac{1}{2}(\omega_{e_0} +
\omega_{e_1})$ is a faithful state with support projection $1$. -/
theorem isFaithful_normalizedTrace_finTwo :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    let φ₀ : WeakDual ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      ((2 : ℝ)⁻¹) • (WeakDual.vectorFunctional e₀ + WeakDual.vectorFunctional e₁)
    ∃ hφ₀ : φ₀ ∈ TauCeti.stateSpace (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      φ₀.IsFaithful ∧
      φ₀.supportProjection (WeakDual.isPositive_of_mem_stateSpace hφ₀) = 1 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  let φ₀ : WeakDual ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ((2 : ℝ)⁻¹) • (WeakDual.vectorFunctional e₀ + WeakDual.vectorFunctional e₁)
  have hpos : φ₀.IsPositive :=
    ((WeakDual.isPositive_vectorFunctional e₀).add
      (WeakDual.isPositive_vectorFunctional e₁)).smul_real (by positivity)
  have hφ₀ : φ₀ ∈ TauCeti.stateSpace (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    refine ⟨hpos, ?_⟩
    change ((2 : ℝ)⁻¹ : ℝ) • (WeakDual.vectorFunctional e₀ 1 + WeakDual.vectorFunctional e₁ 1) = 1
    rw [WeakDual.vectorFunctional_apply, WeakDual.vectorFunctional_apply,
      one_apply_eq_self, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      norm_euclideanSingle 0, norm_euclideanSingle 1, Complex.real_smul]
    norm_num
  have hfaith : φ₀.IsFaithful := by
    intro T hT
    have hval : φ₀ (star T * T) =
        (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((‖T e₀‖ ^ 2 + ‖T e₁‖ ^ 2 : ℝ) : ℂ) := by
      change ((2 : ℝ)⁻¹ : ℝ) • (WeakDual.vectorFunctional e₀ (star T * T) +
        WeakDual.vectorFunctional e₁ (star T * T)) = _
      rw [WeakDual.vectorFunctional_apply, WeakDual.vectorFunctional_apply,
        mul_apply_eq_comp, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, Complex.real_smul]
      congr 1
      norm_cast
    rw [hval, mul_eq_zero] at hT
    rcases hT with h2 | hsum
    · exfalso
      norm_num at h2
    · have hsum_re : ‖T e₀‖ ^ 2 + ‖T e₁‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hsum
      have hTe0 : T e₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg ‖T e₀‖, sq_nonneg ‖T e₁‖]))
      have hTe1 : T e₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg ‖T e₀‖, sq_nonneg ‖T e₁‖]))
      ext1 v
      rw [euclideanFinTwo_decomp v, map_add, map_smul, map_smul, hTe0, hTe1,
        smul_zero, smul_zero, add_zero, zero_apply]
  exact ⟨hφ₀, hfaith, (WeakDual.isFaithful_iff_supportProjection_eq_one φ₀ hpos).mp hfaith⟩

end BenchmarkWitnesses

end CStarAlgebra
