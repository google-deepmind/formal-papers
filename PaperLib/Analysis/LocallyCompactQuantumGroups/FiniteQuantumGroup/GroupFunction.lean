module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.IdempotentState

/-!
# The Commutative Finite-Group $C^*$-Hopf Algebra $C(G)$

Following Van Daele, Woronowicz, Kawada--Itô, and Franz--Skalski, this module constructs the
commutative function $C^*$-Hopf algebra $C(G)$ (`GroupFunctionAlgebra G`) of a finite group $G$ as
a dedicated type wrapper around $G \to \mathbb{C}$ (avoiding Mathlib's product coalgebra
`Pi.instCoalgebra`), and establishes its complete finite-quantum-group calculus:

1. **Commutative $C^*$-algebra carrier, Dirac basis, and $*$-projection classification**:
   `GroupFunctionAlgebra G` carries pointwise `CommCStarAlgebra`, `PartialOrder`,
   `StarOrderedRing`, and `FiniteDimensional` instances, the Dirac delta basis `deltaBasis G`
   (`delta`), and subset indicator projections `indicatorProj`, classifying all $*$-projections as
   subset indicators (`isStarProjection_iff_exists_indicatorProj`).
2. **Group $C^*$-Hopf algebra structure and finite-quantum-group evaluations**: equips
   `GroupFunctionAlgebra G` with $\Delta(f)(x, y) = f(xy)$, $\varepsilon(f) = f(1)$, and
   $(S f)(g) = f(g^{-1})$ (`GroupFunctionAlgebra.instCStarHopfAlgebra`), evaluates the Van Daele
   Haar state ($\pi_{C(G)}(f) = |G|^{-1}\sum_{g \in G} f(g)$), Haar projection ($\delta_1$), Markov
   slice operators, Dirac convolution, state probability weights, and support projections
   (`supportProjection_eq_indicatorProj`), and proves Kawada--Itô's subgroup characterization of
   group-like projections (`isGroupLikeProj_iff_exists_subgroup`).

## Main declarations

* `GroupFunctionAlgebra`, `GroupFunctionAlgebra.ofFn`, `GroupFunctionAlgebra.ofFnStarAlgEquiv`,
  `GroupFunctionAlgebra.ofFnLinearEquiv`, `GroupFunctionAlgebra.delta`,
  `GroupFunctionAlgebra.deltaBasis`, `GroupFunctionAlgebra.indicatorProj`,
  `GroupFunctionAlgebra.isStarProjection_indicatorProj`,
  `GroupFunctionAlgebra.isStarProjection_iff_exists_indicatorProj`.
* `GroupFunctionAlgebra.instCStarHopfAlgebra`, `GroupFunctionAlgebra.comul_delta`,
  `CStarHopfAlgebra.haarState_groupFunctionAlgebra_apply`,
  `CStarHopfAlgebra.haarProjection_groupFunctionAlgebra`,
  `CStarHopfAlgebra.markovSlice_groupFunctionAlgebra_apply`,
  `WeakDual.conv_groupFunctionAlgebra_delta`,
  `GroupFunctionAlgebra.supportProjection_eq_indicatorProj`,
  `GroupFunctionAlgebra.isGroupLikeProj_indicatorProj_subgroup`,
  `GroupFunctionAlgebra.isGroupLikeProj_iff_exists_subgroup`.

## References

* J. P. McCarthy, *The Ergodic Theorem for Random Walks on Finite Quantum Groups*,
  arXiv:2004.01234 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Coalgebra HopfAlgebra
open scoped CStarAlgebra ComplexOrder TensorProduct

/-! ### 1. The Commutative Function $C^*$-Algebra $C(G)$ (`GroupFunctionAlgebra G`) -/

/-- The algebra $C(G) = \mathbb{C}^G$ of complex-valued functions on $G$, wrapped as a one-field
structure around `G → ℂ` so that its group $C^*$-Hopf coalgebra structure does not collide with
Mathlib's product coalgebra `Pi.instCoalgebra`. -/
structure GroupFunctionAlgebra (G : Type*) where
  /-- Constructor wrapping a function `G → ℂ` in `GroupFunctionAlgebra G`. -/
  ofFnMk ::
  /-- Underlying function `G → ℂ` of an element of `GroupFunctionAlgebra G`. -/
  toFn : G → ℂ

namespace GroupFunctionAlgebra

section BasicCarrier
variable {G : Type*}

/-- Canonical equivalence `(G → ℂ) ≃ GroupFunctionAlgebra G`. -/
def ofFn : (G → ℂ) ≃ GroupFunctionAlgebra G := ⟨ofFnMk, toFn, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `GroupFunctionAlgebra.ofFn`. -/
theorem ofFn_def :
    (ofFn : (G → ℂ) ≃ GroupFunctionAlgebra G) = ⟨ofFnMk, toFn, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Function-like coercion evaluating elements of `GroupFunctionAlgebra G` on $G$. -/
instance instFunLike : FunLike (GroupFunctionAlgebra G) G ℂ where
  coe := toFn
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : GroupFunctionAlgebra G} (h : ∀ x : G, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem toFn_eq_coe (f : GroupFunctionAlgebra G) : f.toFn = ⇑f := rfl

@[simp, grind =] theorem ofFnMk_apply (f : G → ℂ) (x : G) :
    (ofFnMk f : GroupFunctionAlgebra G) x = f x := rfl

@[simp, grind =] theorem ofFn_apply (f : G → ℂ) (x : G) : ofFn f x = f x := rfl

@[simp, grind =] theorem ofFn_symm_apply (f : GroupFunctionAlgebra G) (x : G) :
    ofFn.symm f x = f x := rfl

@[simp, grind =] theorem ofFn_coe (f : GroupFunctionAlgebra G) : ofFn (⇑f) = f := rfl

/-- Pointwise commutative ring structure on `GroupFunctionAlgebra G`. -/
instance instCommRing : CommRing (GroupFunctionAlgebra G) where
  zero := ⟨0⟩; one := ⟨1⟩; add f g := ⟨f.toFn + g.toFn⟩; neg f := ⟨-f.toFn⟩
  sub f g := ⟨f.toFn - g.toFn⟩; mul f g := ⟨f.toFn * g.toFn⟩
  nsmul n f := ⟨n • f.toFn⟩; zsmul n f := ⟨n • f.toFn⟩; npow n f := ⟨f.toFn ^ n⟩
  natCast n := ⟨n⟩; intCast n := ⟨n⟩
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  nsmul_zero _ := ext fun _ ↦ zero_smul ℕ _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _
  zsmul_zero' _ := ext fun _ ↦ zero_smul ℤ _
  zsmul_succ' _ _ := ext fun _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext fun _ ↦ SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  zero_mul _ := ext fun _ ↦ zero_mul _
  mul_zero _ := ext fun _ ↦ mul_zero _
  left_distrib _ _ _ := ext fun _ ↦ mul_add _ _ _
  right_distrib _ _ _ := ext fun _ ↦ add_mul _ _ _
  mul_comm _ _ := ext fun _ ↦ mul_comm _ _
  npow_zero _ := ext fun _ ↦ pow_zero _
  npow_succ _ _ := ext fun _ ↦ pow_succ _ _
  natCast_zero := ext fun _ ↦ Nat.cast_zero
  natCast_succ _ := ext fun _ ↦ Nat.cast_succ _
  intCast_ofNat _ := ext fun _ ↦ Int.cast_natCast _
  intCast_negSucc _ := ext fun _ ↦ Int.cast_negSucc _

/-- Pointwise complex algebra structure on `GroupFunctionAlgebra G`. -/
instance instAlgebra : Algebra ℂ (GroupFunctionAlgebra G) where
  smul c f := ⟨c • f.toFn⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap ℂ (G → ℂ) c⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := rfl

/-- Pointwise conjugate $*$-ring structure on `GroupFunctionAlgebra G`. -/
instance instStarRing : StarRing (GroupFunctionAlgebra G) where
  star f := ⟨star f.toFn⟩
  star_involutive _ := ext fun _ ↦ star_star _
  star_mul _ _ := ext fun _ ↦ star_mul _ _
  star_add _ _ := ext fun _ ↦ star_add _ _

/-- Pointwise conjugate-linear `StarModule ℂ` structure on `GroupFunctionAlgebra G`. -/
instance instStarModule : StarModule ℂ (GroupFunctionAlgebra G) where
  star_smul c f := ext fun x ↦ star_smul c (f x)

/-- Pointwise complex partial order on `GroupFunctionAlgebra G`. -/
instance instPartialOrder : PartialOrder (GroupFunctionAlgebra G) :=
  PartialOrder.lift toFn DFunLike.coe_injective

@[simp, grind =] theorem zero_apply (x : G) : (0 : GroupFunctionAlgebra G) x = 0 := rfl

@[simp, grind =] theorem one_apply (x : G) : (1 : GroupFunctionAlgebra G) x = 1 := rfl

@[simp, grind =] theorem add_apply (f g : GroupFunctionAlgebra G) (x : G) :
    (f + g) x = f x + g x := rfl

@[simp, grind =] theorem sub_apply (f g : GroupFunctionAlgebra G) (x : G) :
    (f - g) x = f x - g x := rfl

@[simp, grind =] theorem neg_apply (f : GroupFunctionAlgebra G) (x : G) : (-f) x = -f x := rfl

@[simp, grind =] theorem mul_apply (f g : GroupFunctionAlgebra G) (x : G) :
    (f * g) x = f x * g x := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : GroupFunctionAlgebra G) (x : G) :
    (c • f) x = c * f x := rfl

@[simp, grind =] theorem algebraMap_apply (c : ℂ) (x : G) :
    algebraMap ℂ (GroupFunctionAlgebra G) c x = c := rfl

@[simp, grind =] theorem star_apply (f : GroupFunctionAlgebra G) (x : G) :
    (star f) x = star (f x) := rfl

/-- Pointwise `StarOrderedRing` structure on `GroupFunctionAlgebra G`. -/
instance instStarOrderedRing : StarOrderedRing (GroupFunctionAlgebra G) where
  le_iff f g := by
    refine ⟨fun h ↦ ?_, fun ⟨p, hp, hfg⟩ x ↦ ?_⟩
    · let s : GroupFunctionAlgebra G := ⟨fun x ↦ ((g x - f x).re.sqrt : ℂ)⟩
      refine ⟨star s * s, AddSubmonoid.subset_closure ⟨s, rfl⟩, ext fun x ↦ ?_⟩
      obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (sub_nonneg.mpr (show f x ≤ g x from h x))
      have hsq : star (s x) * s x = g x - f x := by
        change star ((g x - f x).re.sqrt : ℂ) * ((g x - f x).re.sqrt : ℂ) = g x - f x
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hre]
        exact Complex.ext rfl him
      rw [add_apply, mul_apply, star_apply, hsq, add_sub_cancel]
    · subst hfg
      refine le_add_of_nonneg_right (AddSubmonoid.closure_induction
        (fun _ ⟨s, hs⟩ ↦ hs ▸ star_mul_self_nonneg (s x)) le_rfl (fun _ _ _ _ ↦ add_nonneg) hp)

@[simp, grind =]
theorem sum_apply {ι : Type*} (s : Finset ι) (F : ι → GroupFunctionAlgebra G) (x : G) :
    (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

theorem le_iff {f g : GroupFunctionAlgebra G} : f ≤ g ↔ ∀ x : G, f x ≤ g x := Iff.rfl

theorem nonneg_iff {f : GroupFunctionAlgebra G} : (0 : GroupFunctionAlgebra G) ≤ f ↔
    ∀ x : G, 0 ≤ f x := Iff.rfl

/-- Canonical unital $*$-algebra isomorphism `(G → ℂ) ≃⋆ₐ[ℂ] GroupFunctionAlgebra G`. -/
def ofFnStarAlgEquiv (G : Type*) : (G → ℂ) ≃⋆ₐ[ℂ] GroupFunctionAlgebra G where
  toEquiv := ofFn
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Canonical $\mathbb{C}$-linear isomorphism `(G → ℂ) ≃ₗ[ℂ] GroupFunctionAlgebra G`. -/
def ofFnLinearEquiv (G : Type*) : (G → ℂ) ≃ₗ[ℂ] GroupFunctionAlgebra G :=
  (ofFnStarAlgEquiv G).toAlgEquiv.toLinearEquiv

@[simp, grind =] theorem ofFnLinearEquiv_apply (f : G → ℂ) : ofFnLinearEquiv G f = ofFn f := rfl

@[simp, grind =] theorem ofFnLinearEquiv_symm_apply (f : GroupFunctionAlgebra G) :
    (ofFnLinearEquiv G).symm f = ⇑f := rfl

/-- The Dirac delta function $\delta_s \in C(G)$ at $s \in G$. -/
def delta (s : G) : GroupFunctionAlgebra G := ofFn (Set.indicator {s} 1)

/-- Definitional unfolding of `GroupFunctionAlgebra.delta`. -/
theorem delta_def (s : G) : delta s = ofFn (Set.indicator {s} 1) := rfl

theorem delta_apply (s t : G) [Decidable (t = s)] : delta s t = if t = s then 1 else 0 := by
  rw [delta_def, ofFn_apply, Set.indicator_apply]
  by_cases h : t = s
  · subst h; simp
  · have hnot : t ∉ ({s} : Set G) := by simp [h]
    simp [h, hnot]

@[simp, grind =] theorem delta_self (s : G) : delta s s = 1 := by classical simp [delta_apply]

theorem delta_of_ne {s t : G} (h : t ≠ s) : delta s t = 0 := by classical simp [delta_apply, h]

@[simp, grind =] theorem star_delta (s : G) : star (delta s) = delta s := by
  ext t; classical simp [delta_apply]

@[simp, grind =] theorem delta_mul_self (s : G) : delta s * delta s = delta s := by
  ext t; classical by_cases h : t = s <;> simp [delta_apply, h]

theorem delta_mul_of_ne {s t : G} (h : s ≠ t) : delta s * delta t = 0 := by
  ext x; by_cases hx : x = s
  · subst hx; simp [delta_of_ne h]
  · simp [delta_of_ne hx]

/-- The indicator $*$-projection $\mathbf{1}_S \in C(G)$ of a subset $S \subseteq G$. -/
def indicatorProj (S : Set G) : GroupFunctionAlgebra G := ofFn (Set.indicator S 1)

/-- Definitional unfolding of `GroupFunctionAlgebra.indicatorProj`. -/
theorem indicatorProj_def (S : Set G) : indicatorProj S = ofFn (Set.indicator S 1) := rfl

theorem indicatorProj_apply (S : Set G) (t : G) [Decidable (t ∈ S)] :
    indicatorProj S t = if t ∈ S then 1 else 0 := by
  rw [indicatorProj_def, ofFn_apply, Set.indicator_apply]; rfl

@[simp, grind =] theorem indicatorProj_of_mem {S : Set G} {t : G} (h : t ∈ S) :
    indicatorProj S t = 1 := by classical simp [indicatorProj_apply, h]

@[simp, grind =] theorem indicatorProj_of_notMem {S : Set G} {t : G} (h : t ∉ S) :
    indicatorProj S t = 0 := by classical simp [indicatorProj_apply, h]

theorem delta_eq_indicatorProj_singleton (s : G) : delta s = indicatorProj {s} := rfl

@[simp, grind =] theorem indicatorProj_empty : indicatorProj (∅ : Set G) = 0 := ext fun _ ↦ by simp

@[simp, grind =] theorem indicatorProj_univ : indicatorProj (Set.univ : Set G) = 1 :=
  ext fun _ ↦ by simp

@[simp, grind =] theorem star_indicatorProj (S : Set G) :
    star (indicatorProj S) = indicatorProj S :=
  ext fun t ↦ by by_cases h : t ∈ S <;> simp [h]

@[simp, grind =] theorem indicatorProj_inter (S T : Set G) :
    indicatorProj (S ∩ T) = indicatorProj S * indicatorProj T :=
  ext fun t ↦ by by_cases hs : t ∈ S <;> by_cases ht : t ∈ T <;> simp [hs, ht]

theorem indicatorProj_compl (S : Set G) : indicatorProj Sᶜ = 1 - indicatorProj S :=
  ext fun t ↦ by by_cases h : t ∈ S <;> simp [h]

/-- Every subset indicator `indicatorProj S` is a $*$-projection in `GroupFunctionAlgebra G`. -/
theorem isStarProjection_indicatorProj (S : Set G) : IsStarProjection (indicatorProj S) :=
  ⟨by rw [IsIdempotentElem, ← indicatorProj_inter, Set.inter_self],
   by rw [IsSelfAdjoint, star_indicatorProj]⟩

/-- Every Dirac delta `delta s` is a $*$-projection in `GroupFunctionAlgebra G`. -/
theorem isStarProjection_delta (s : G) : IsStarProjection (delta s) :=
  isStarProjection_indicatorProj {s}

theorem delta_nonneg (s : G) : 0 ≤ delta s := (isStarProjection_delta s).nonneg

/-- Injectivity of `GroupFunctionAlgebra.indicatorProj`. -/
theorem indicatorProj_injective : Function.Injective (indicatorProj (G := G)) := fun S T h ↦ by
  ext x
  refine ⟨fun hx ↦ by_contra fun hxT ↦ one_ne_zero (α := ℂ) ?_,
    fun hx ↦ by_contra fun hxS ↦ zero_ne_one (α := ℂ) ?_⟩
  · simpa [hx, hxT] using DFunLike.congr_fun h x
  · simpa [hxS, hx] using DFunLike.congr_fun h x

@[simp, grind =] theorem indicatorProj_inj {S T : Set G} :
    indicatorProj S = indicatorProj T ↔ S = T := indicatorProj_injective.eq_iff

@[simp, grind =] theorem indicatorProj_eq_zero_iff {S : Set G} : indicatorProj S = 0 ↔ S = ∅ := by
  rw [← indicatorProj_empty, indicatorProj_inj]

@[simp, grind =] theorem indicatorProj_eq_one_iff {S : Set G} :
    indicatorProj S = 1 ↔ S = Set.univ := by rw [← indicatorProj_univ, indicatorProj_inj]

@[simp, grind =] theorem indicatorProj_le_indicatorProj_iff {S T : Set G} :
    indicatorProj S ≤ indicatorProj T ↔ S ⊆ T := by
  refine ⟨fun h x hxS ↦ by_contra fun hxT ↦ ?_, fun h x ↦ ?_⟩
  · have hle : indicatorProj S x ≤ indicatorProj T x := h x
    rw [indicatorProj_of_mem hxS, indicatorProj_of_notMem hxT] at hle
    exact zero_lt_one.not_ge (Complex.real_le_real.mp hle)
  · change indicatorProj S x ≤ indicatorProj T x
    by_cases hxS : x ∈ S
    · rw [indicatorProj_of_mem hxS, indicatorProj_of_mem (h hxS)]
    · rw [indicatorProj_of_notMem hxS]; exact (isStarProjection_indicatorProj T).nonneg x

/-- Pointwise $\{0, 1\}$-dichotomy for $*$-projections in `GroupFunctionAlgebra G`. -/
theorem apply_eq_zero_or_one_of_isStarProjection {p : GroupFunctionAlgebra G}
    (hp : IsStarProjection p) (x : G) : p x = 0 ∨ p x = 1 := by
  have hmul : p x * (p x - 1) = 0 := by
    rw [mul_sub, mul_one, ← mul_apply, hp.isIdempotentElem.eq, sub_self]
  exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp

/-- Every $*$-projection $p \in C(G)$ equals the indicator of $\{x \in G : p(x) = 1\}$. -/
theorem eq_indicatorProj_of_isStarProjection {p : GroupFunctionAlgebra G}
    (hp : IsStarProjection p) : p = indicatorProj {x : G | p x = 1} := by
  ext x; rcases apply_eq_zero_or_one_of_isStarProjection hp x with hx0 | hx1
  · rw [hx0, indicatorProj_of_notMem (by simp [hx0])]
  · rw [hx1, indicatorProj_of_mem hx1]

/-- **Classification of $*$-projections in $C(G)$**: $p$ is a $*$-projection if and only if
$p = \mathbf{1}_S$ for some subset $S \subseteq G$. -/
theorem isStarProjection_iff_exists_indicatorProj {p : GroupFunctionAlgebra G} :
    IsStarProjection p ↔ ∃ S : Set G, p = indicatorProj S :=
  ⟨fun hp ↦ ⟨{x : G | p x = 1}, eq_indicatorProj_of_isStarProjection hp⟩,
   fun ⟨S, hS⟩ ↦ hS ▸ isStarProjection_indicatorProj S⟩

end BasicCarrier

section FiniteCarrier
variable {G : Type*} [Fintype G]

/-- Pointwise supremum `NormedCommRing` structure on `GroupFunctionAlgebra G` for finite $G$. -/
instance instNormedCommRing : NormedCommRing (GroupFunctionAlgebra G) where
  dist f g := dist (⇑f : G → ℂ) (⇑g)
  dist_self f := dist_self (⇑f : G → ℂ)
  dist_comm f g := dist_comm (⇑f : G → ℂ) (⇑g)
  dist_triangle f g h := dist_triangle (⇑f : G → ℂ) (⇑g) (⇑h)
  edist_dist f g := edist_dist (⇑f : G → ℂ) (⇑g)
  eq_of_dist_eq_zero h := DFunLike.coe_injective (eq_of_dist_eq_zero h)
  norm f := ‖(⇑f : G → ℂ)‖
  dist_eq f g := dist_eq_norm_neg_add (⇑f : G → ℂ) (⇑g)
  norm_mul_le f g := norm_mul_le (⇑f : G → ℂ) (⇑g)
  mul_comm := mul_comm

theorem norm_def (f : GroupFunctionAlgebra G) : ‖f‖ = ‖(⇑f : G → ℂ)‖ := rfl

/-- Pointwise `NormedAlgebra ℂ` structure on `GroupFunctionAlgebra G` for finite $G$. -/
instance instNormedAlgebra : NormedAlgebra ℂ (GroupFunctionAlgebra G) where
  norm_smul_le r f := norm_smul_le r (⇑f : G → ℂ)

/-- $C^*$-norm identity on `GroupFunctionAlgebra G` for finite $G$. -/
instance instCStarRing : CStarRing (GroupFunctionAlgebra G) where
  norm_mul_self_le f := CStarRing.norm_mul_self_le (x := (⇑f : G → ℂ))

/-- Finite-dimensionality of `GroupFunctionAlgebra G` over $\mathbb{C}$ for finite $G$. -/
instance instFiniteDimensional : FiniteDimensional ℂ (GroupFunctionAlgebra G) :=
  Module.Finite.equiv (ofFnLinearEquiv G)

/-- Completeness of `GroupFunctionAlgebra G` for finite $G$. -/
instance instCompleteSpace : CompleteSpace (GroupFunctionAlgebra G) :=
  FiniteDimensional.completeSpace ℂ (GroupFunctionAlgebra G)

/-- Pointwise supremum `CommCStarAlgebra` structure on `GroupFunctionAlgebra G` for finite $G$. -/
instance instCommCStarAlgebra : CommCStarAlgebra (GroupFunctionAlgebra G) where

/-- Expansion of $f \in C(G)$ in the Dirac delta basis: $\sum_{s \in G} f(s) \delta_s = f$. -/
theorem sum_smul_delta (f : GroupFunctionAlgebra G) : ∑ s : G, f s • delta s = f := by
  ext t; classical simp [delta_apply]

/-- Partition of unity $\sum_{s \in G} \delta_s = 1$ in `GroupFunctionAlgebra G`. -/
@[simp, grind =]
theorem sum_delta : (∑ s : G, delta s : GroupFunctionAlgebra G) = 1 := by
  simpa using sum_smul_delta (1 : GroupFunctionAlgebra G)

variable (G) in
/-- The canonical $\mathbb{C}$-basis $(\delta_s)_{s \in G}$ of `GroupFunctionAlgebra G`. -/
def deltaBasis : Module.Basis G ℂ (GroupFunctionAlgebra G) :=
  Module.Basis.ofRepr
    ((ofFnLinearEquiv G).symm.trans (Finsupp.linearEquivFunOnFinite ℂ ℂ G).symm)

@[simp, grind =] theorem deltaBasis_repr_apply (f : GroupFunctionAlgebra G) (s : G) :
    (deltaBasis G).repr f s = f s := rfl

@[simp, grind =] theorem deltaBasis_coord_apply (s : G) (f : GroupFunctionAlgebra G) :
    (deltaBasis G).coord s f = f s := rfl

@[simp, grind =] theorem deltaBasis_apply (s : G) : deltaBasis G s = delta s := by
  ext t; classical
  have ht := DFunLike.congr_fun ((deltaBasis G).repr_self s) t
  rw [deltaBasis_repr_apply] at ht
  rw [ht, Finsupp.single_apply, delta_apply]

private lemma tensorBasis_coord_tmul (f g : GroupFunctionAlgebra G) (x y : G) :
    ((deltaBasis G).tensorProduct (deltaBasis G)).coord (x, y) (f ⊗ₜ[ℂ] g) = f x * g y := by
  rw [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    deltaBasis_repr_apply, deltaBasis_repr_apply, smul_eq_mul, mul_comm]

private lemma tensorBasis_coord_mul (u v : GroupFunctionAlgebra G ⊗[ℂ] GroupFunctionAlgebra G)
    (x y : G) :
    ((deltaBasis G).tensorProduct (deltaBasis G)).coord (x, y) (u * v) =
      ((deltaBasis G).tensorProduct (deltaBasis G)).coord (x, y) u *
        ((deltaBasis G).tensorProduct (deltaBasis G)).coord (x, y) v := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul]
  | tmul f₁ f₂ =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ jh₁ jh₂ => rw [mul_add, map_add, map_add, jh₁, jh₂, mul_add]
    | tmul g₁ g₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorBasis_coord_tmul, mul_apply]; ring

private lemma tensorBasis_coord_star (u : GroupFunctionAlgebra G ⊗[ℂ] GroupFunctionAlgebra G)
    (x y : G) :
    ((deltaBasis G).tensorProduct (deltaBasis G)).coord (x, y) (star u) =
      star (((deltaBasis G).tensorProduct (deltaBasis G)).coord (x, y) u) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ => rw [star_add, map_add, map_add, ih₁, ih₂, star_add]
  | tmul f g =>
      simp only [TensorProduct.star_tmul, tensorBasis_coord_tmul, star_apply, star_mul, mul_comm]

private lemma sum_sum_delta_apply (F : G → G → ℂ) (x y : G) :
    (∑ a : G, ∑ b : G, F a b * (delta a x * delta b y)) = F x y := by
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hby; simp [delta_of_ne hby.symm]
    · intro hy; exact False.elim (hy (Finset.mem_univ y))
  · intro a _ hax; exact Finset.sum_eq_zero fun _ _ ↦ by simp [delta_of_ne hax.symm]
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

private lemma weakDual_sum_eval {ι : Type*} (ν : WeakDual ℂ (GroupFunctionAlgebra G))
    (s : Finset ι) (F : ι → GroupFunctionAlgebra G) :
    ν (∑ i ∈ s, F i) = ∑ i ∈ s, ν (F i) :=
  map_sum (WeakDual.toStrongDual ν) F s

/-- Every positive functional $\nu$ on $C(G)$ takes nonnegative values on each $\delta_g$. -/
theorem apply_delta_nonneg_of_isPositive {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν.IsPositive) (g : G) : 0 ≤ ν (delta g) :=
  hν (delta g) (delta_nonneg g)

/-- Every state $\nu \in S(C(G))$ assigns nonnegative mass to each $\delta_g$. -/
theorem apply_delta_nonneg_of_mem_stateSpace {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G)) (g : G) : 0 ≤ ν (delta g) :=
  apply_delta_nonneg_of_isPositive (WeakDual.isPositive_of_mem_stateSpace hν) g

/-- Total-mass normalization $\sum_{g \in G} \nu(\delta_g) = 1$ for any state $\nu \in S(C(G))$. -/
theorem sum_apply_delta_of_mem_stateSpace {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G)) :
    ∑ g : G, ν (delta g) = 1 := by
  rw [← weakDual_sum_eval, sum_delta, TauCeti.map_one_of_mem_stateSpace hν]

/-- Evaluation of any weak-$*$ functional $\nu$ on `indicatorProj S` as a sum over $S$. -/
theorem apply_indicatorProj (ν : WeakDual ℂ (GroupFunctionAlgebra G)) (S : Set G) :
    ν (indicatorProj S) = ∑ g : G, S.indicator (fun x ↦ ν (delta x)) g := by
  conv_lhs => rw [← sum_smul_delta (indicatorProj S)]
  rw [weakDual_sum_eval]
  exact Finset.sum_congr rfl fun g _ ↦ by by_cases hg : g ∈ S <;> simp [hg]

/-- Conditional `ite` form of `GroupFunctionAlgebra.apply_indicatorProj`. -/
theorem apply_indicatorProj_ite (ν : WeakDual ℂ (GroupFunctionAlgebra G)) (S : Set G)
    [DecidablePred (· ∈ S)] :
    ν (indicatorProj S) = ∑ g : G, if g ∈ S then ν (delta g) else 0 := by
  rw [apply_indicatorProj]
  exact Finset.sum_congr rfl fun g _ ↦ by by_cases hg : g ∈ S <;> simp [hg]

/-- **Support projection on $C(G)$**: for any positive functional $\nu$ on `GroupFunctionAlgebra G`,
its support projection is $\mathbf{1}_{\{g \in G : \nu(\delta_g) \neq 0\}}$. -/
theorem supportProjection_eq_indicatorProj {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν.IsPositive) :
    ν.supportProjection hν = indicatorProj {g : G | ν (delta g) ≠ 0} := by
  let Z : Set G := {g : G | ν (delta g) = 0}
  have hgen : indicatorProj Z =
      (ν.leftNullIdeal hν).leftIdealGenerator
        (ν.isClosedLeftIdeal_leftNullIdeal hν).mul_mem := by
    refine Submodule.eq_leftIdealGenerator_of_isStarProjection
      (ν.isClosedLeftIdeal_leftNullIdeal hν).mul_mem (isStarProjection_indicatorProj Z) fun f ↦ ?_
    rw [WeakDual.mem_leftNullIdeal_iff]
    have hquad : star f * f = ∑ g : G, ((‖f g‖ ^ 2 : ℝ) : ℂ) • delta g := by
      conv_lhs => rw [← sum_smul_delta (star f * f)]
      exact Finset.sum_congr rfl fun g _ ↦ by
        rw [mul_apply, star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hval : ν (star f * f) = ∑ g : G, ((‖f g‖ ^ 2 : ℝ) : ℂ) * ν (delta g) := by
      rw [hquad, weakDual_sum_eval]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [map_smul, smul_eq_mul]
    have hterm_nn (g : G) : 0 ≤ ‖f g‖ ^ 2 * (ν (delta g)).re :=
      mul_nonneg (sq_nonneg _) (Complex.nonneg_iff.mp (apply_delta_nonneg_of_isPositive hν g)).1
    refine ⟨fun hf0 ↦ ext fun g ↦ ?_, fun hfq ↦ ?_⟩
    · have hre0 : ∑ x : G, ‖f x‖ ^ 2 * (ν (delta x)).re = 0 := by
        simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] using
          congrArg Complex.re (hval.symm.trans hf0)
      have hg0 : ‖f g‖ ^ 2 * (ν (delta g)).re = 0 :=
        le_antisymm (hre0 ▸ Finset.single_le_sum (fun x _ ↦ hterm_nn x) (Finset.mem_univ g))
          (hterm_nn g)
      by_cases hgZ : g ∈ Z
      · rw [mul_apply, indicatorProj_of_mem hgZ, mul_one]
      · have hre_ne : (ν (delta g)).re ≠ 0 := fun hr ↦ hgZ <|
          Complex.ext hr (Complex.nonneg_iff.mp (apply_delta_nonneg_of_isPositive hν g)).2.symm
        have hfg : f g = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hg0).resolve_right hre_ne))
        rw [mul_apply, hfg, zero_mul]
    · rw [hval]; refine Finset.sum_eq_zero fun g _ ↦ ?_
      by_cases hgZ : g ∈ Z
      · rw [show ν (delta g) = 0 from hgZ, mul_zero]
      · have hg := DFunLike.congr_fun hfq g
        rw [mul_apply, indicatorProj_of_notMem hgZ, mul_zero] at hg
        simp [hg]
  rw [WeakDual.supportProjection_def, ← hgen, ← indicatorProj_compl]; rfl

end FiniteCarrier

/-! ### 2. Group $C^*$-Hopf Structure and Kawada--Itô Classification on $C(G)$ -/

section GroupHopf
variable {G : Type*} [Group G]

/-- Linear counit $\varepsilon(f) = f(1)$ on `GroupFunctionAlgebra G`. -/
def counitLinear : GroupFunctionAlgebra G →ₗ[ℂ] ℂ :=
  { toFun := fun f ↦ f 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Linear antipode $(S f)(g) = f(g^{-1})$ on `GroupFunctionAlgebra G`. -/
def antipodeLinear : GroupFunctionAlgebra G →ₗ[ℂ] GroupFunctionAlgebra G :=
  { toFun := fun f ↦ ofFn fun g ↦ f g⁻¹, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma antipodeLinear_apply (f : GroupFunctionAlgebra G) (g : G) :
    antipodeLinear f g = f g⁻¹ := rfl

variable [Fintype G]

/-- Linear comultiplication $\Delta(f) = \sum_{x, y \in G} f(xy)\,\delta_x \otimes \delta_y$ on
`GroupFunctionAlgebra G`. -/
def comulLinear :
    GroupFunctionAlgebra G →ₗ[ℂ] GroupFunctionAlgebra G ⊗[ℂ] GroupFunctionAlgebra G where
  toFun f := ∑ x : G, ∑ y : G, f (x * y) • (delta x ⊗ₜ[ℂ] delta y)
  map_add' _ _ := by simp only [add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [smul_apply, RingHom.id_apply, Finset.smul_sum, mul_smul]

private lemma tensorBasis_coord_comulLinear (f : GroupFunctionAlgebra G) (x y : G) :
    ((deltaBasis G).tensorProduct (deltaBasis G)).coord (x, y) (comulLinear f) = f (x * y) := by
  change ((deltaBasis G).tensorProduct (deltaBasis G)).coord (x, y)
    (∑ a : G, ∑ b : G, f (a * b) • (delta a ⊗ₜ[ℂ] delta b)) = f (x * y)
  simp only [map_sum, map_smul, tensorBasis_coord_tmul, smul_eq_mul]
  exact sum_sum_delta_apply (fun a b ↦ f (a * b)) x y

/-- Coalgebra structure on `GroupFunctionAlgebra G` via group multiplication and evaluation at
$1 \in G$. -/
instance instCoalgebra : Coalgebra ℂ (GroupFunctionAlgebra G) where
  comul := comulLinear
  counit := counitLinear
  coassoc := by
    let B₂ := (deltaBasis G).tensorProduct (deltaBasis G)
    let B₃ := (deltaBasis G).tensorProduct B₂
    have hB₃_tmul (f : GroupFunctionAlgebra G)
        (w : GroupFunctionAlgebra G ⊗[ℂ] GroupFunctionAlgebra G) (x y z : G) :
        B₃.coord (x, (y, z)) (f ⊗ₜ[ℂ] w) = f x * B₂.coord (y, z) w := by
      rw [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply,
        ← Module.Basis.coord_apply, deltaBasis_repr_apply, smul_eq_mul, mul_comm]
    have hB₃_assoc (w : GroupFunctionAlgebra G ⊗[ℂ] GroupFunctionAlgebra G)
        (h : GroupFunctionAlgebra G) (x y z : G) :
        B₃.coord (x, (y, z)) ((TensorProduct.assoc ℂ _ _ _) (w ⊗ₜ[ℂ] h)) =
          B₂.coord (x, y) w * h z := by
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ ih₁ ih₂ =>
          rw [TensorProduct.add_tmul, map_add, map_add, map_add, ih₁, ih₂, add_mul]
      | tmul f g =>
          rw [TensorProduct.assoc_tmul, hB₃_tmul, tensorBasis_coord_tmul, tensorBasis_coord_tmul,
            mul_assoc]
    ext f; refine B₃.ext_elem fun ⟨x, y, z⟩ ↦ ?_
    rw [← B₃.coord_apply, ← B₃.coord_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hlhs : B₃.coord (x, (y, z))
        ((TensorProduct.assoc ℂ _ _ _) (comulLinear.rTensor _ (comulLinear f))) =
        f ((x * y) * z) := by
      change B₃.coord (x, (y, z)) ((TensorProduct.assoc ℂ _ _ _)
        (comulLinear.rTensor _ (∑ a : G, ∑ b : G, f (a * b) • (delta a ⊗ₜ[ℂ] delta b)))) = _
      simp only [map_sum, map_smul, LinearMap.rTensor_tmul, hB₃_assoc, smul_eq_mul]
      simp_rw [B₂, tensorBasis_coord_comulLinear]
      exact sum_sum_delta_apply (fun a b ↦ f (a * b)) (x * y) z
    have hrhs : B₃.coord (x, (y, z)) (comulLinear.lTensor _ (comulLinear f)) =
        f (x * (y * z)) := by
      change B₃.coord (x, (y, z))
        (comulLinear.lTensor _ (∑ a : G, ∑ b : G, f (a * b) • (delta a ⊗ₜ[ℂ] delta b))) = _
      simp only [map_sum, map_smul, LinearMap.lTensor_tmul, hB₃_tmul, smul_eq_mul]
      simp_rw [B₂, tensorBasis_coord_comulLinear]
      exact sum_sum_delta_apply (fun a b ↦ f (a * b)) x (y * z)
    rw [hlhs, hrhs, mul_assoc]
  rTensor_counit_comp_comul := by
    ext f; apply (TensorProduct.lid ℂ (GroupFunctionAlgebra G)).injective; ext x
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.lid_tmul, one_smul]
    change (TensorProduct.lid ℂ _) (counitLinear.rTensor _
      (∑ a : G, ∑ b : G, f (a * b) • (delta a ⊗ₜ[ℂ] delta b))) x = f x
    have hcounit (a : G) : counitLinear (delta a) = delta a 1 := rfl
    simp only [map_sum, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      sum_apply, smul_apply, hcounit]
    exact sum_sum_delta_apply (fun a b ↦ f (a * b)) 1 x |>.trans (by rw [one_mul])
  lTensor_counit_comp_comul := by
    ext f; apply (TensorProduct.rid ℂ (GroupFunctionAlgebra G)).injective; ext x
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      TensorProduct.rid_tmul, one_smul]
    change (TensorProduct.rid ℂ _) (counitLinear.lTensor _
      (∑ a : G, ∑ b : G, f (a * b) • (delta a ⊗ₜ[ℂ] delta b))) x = f x
    have hcounit (b : G) : counitLinear (delta b) = delta b 1 := rfl
    have hcomm (a b : G) : delta b 1 * delta a x = delta a x * delta b 1 := mul_comm _ _
    simp only [map_sum, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      sum_apply, smul_apply, hcounit, hcomm]
    exact sum_sum_delta_apply (fun a b ↦ f (a * b)) x 1 |>.trans (by rw [mul_one])

/-- Explicit double-sum expansion of comultiplication on `GroupFunctionAlgebra G`. -/
theorem comul_apply (f : GroupFunctionAlgebra G) :
    Coalgebra.comul (R := ℂ) f = ∑ x : G, ∑ y : G, f (x * y) • (delta x ⊗ₜ[ℂ] delta y) := rfl

/-- Coordinate evaluation of $\Delta(f)$ against $(\delta_x^*, \delta_y^*)$ equals $f(xy)$. -/
@[grind =]
theorem tensorBasis_coord_comul (f : GroupFunctionAlgebra G) (x y : G) :
    ((deltaBasis G).tensorProduct (deltaBasis G)).coord (x, y) (Coalgebra.comul (R := ℂ) f) =
      f (x * y) :=
  tensorBasis_coord_comulLinear f x y

@[simp, grind =]
theorem tensorBasis_repr_comul (f : GroupFunctionAlgebra G) (x y : G) :
    ((deltaBasis G).tensorProduct (deltaBasis G)).repr (Coalgebra.comul (R := ℂ) f) (x, y) =
      f (x * y) :=
  tensorBasis_coord_comulLinear f x y

@[simp, grind =]
theorem counit_apply (f : GroupFunctionAlgebra G) : Coalgebra.counit (R := ℂ) f = f 1 := rfl

/-- Bialgebra structure on `GroupFunctionAlgebra G`. -/
instance instBialgebra : Bialgebra ℂ (GroupFunctionAlgebra G) :=
  Bialgebra.mk' ℂ (GroupFunctionAlgebra G) rfl
    (fun {f g} ↦ by rw [counit_apply, counit_apply, counit_apply, mul_apply])
    (by
      let B₂ := (deltaBasis G).tensorProduct (deltaBasis G)
      refine B₂.ext_elem fun ⟨x, y⟩ ↦ ?_
      rw [← B₂.coord_apply, ← B₂.coord_apply, tensorBasis_coord_comul,
        Algebra.TensorProduct.one_def, tensorBasis_coord_tmul]
      simp only [one_apply, mul_one])
    (fun {f g} ↦ by
      let B₂ := (deltaBasis G).tensorProduct (deltaBasis G)
      refine B₂.ext_elem fun ⟨x, y⟩ ↦ ?_
      rw [← B₂.coord_apply, ← B₂.coord_apply, tensorBasis_coord_comul, tensorBasis_coord_mul,
        tensorBasis_coord_comul, tensorBasis_coord_comul, mul_apply])

/-- Hopf algebra structure on `GroupFunctionAlgebra G` with antipode $(S f)(g) = f(g^{-1})$. -/
instance instHopfAlgebra : HopfAlgebra ℂ (GroupFunctionAlgebra G) where
  __ := instBialgebra
  antipode := antipodeLinear
  mul_antipode_rTensor_comul := by
    ext f g
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, algebraMap_apply, counit_apply]
    change (LinearMap.mul' ℂ _) (antipodeLinear.rTensor _
      (∑ a : G, ∑ b : G, f (a * b) • (delta a ⊗ₜ[ℂ] delta b))) g = f 1
    simp only [map_sum, map_smul, LinearMap.rTensor_tmul, LinearMap.mul'_apply, sum_apply,
      smul_apply, mul_apply, antipodeLinear_apply]
    exact sum_sum_delta_apply (fun a b ↦ f (a * b)) g⁻¹ g |>.trans (by rw [inv_mul_cancel])
  mul_antipode_lTensor_comul := by
    ext f g
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, algebraMap_apply, counit_apply]
    change (LinearMap.mul' ℂ _) (antipodeLinear.lTensor _
      (∑ a : G, ∑ b : G, f (a * b) • (delta a ⊗ₜ[ℂ] delta b))) g = f 1
    simp only [map_sum, map_smul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, sum_apply,
      smul_apply, mul_apply, antipodeLinear_apply]
    exact sum_sum_delta_apply (fun a b ↦ f (a * b)) g g⁻¹ |>.trans (by rw [mul_inv_cancel])

/-- $*$-coalgebra compatibility $\Delta(f^*) = \Delta(f)^*$ on `GroupFunctionAlgebra G`. -/
instance instStarCoalgebra : TauCeti.StarCoalgebra ℂ (GroupFunctionAlgebra G) where
  comul_star f := by
    let B₂ := (deltaBasis G).tensorProduct (deltaBasis G)
    refine B₂.ext_elem fun ⟨x, y⟩ ↦ ?_
    rw [← B₂.coord_apply, ← B₂.coord_apply, tensorBasis_coord_comul, tensorBasis_coord_star,
      tensorBasis_coord_comul, star_apply]

/-- **Commutative finite-group $C^*$-Hopf algebra instance** on `GroupFunctionAlgebra G`. -/
instance instCStarHopfAlgebra : CStarHopfAlgebra (GroupFunctionAlgebra G) where

@[simp, grind =]
theorem antipode_apply (f : GroupFunctionAlgebra G) (g : G) :
    (HopfAlgebra.antipode ℂ f) g = f g⁻¹ := rfl

@[simp, grind =]
theorem antipode_delta (s : G) : HopfAlgebra.antipode ℂ (delta s) = delta s⁻¹ := by
  ext g; classical
  rw [antipode_apply, delta_apply, delta_apply]
  by_cases h : g = s⁻¹
  · subst h; simp
  · simp [h, show g⁻¹ ≠ s from fun hc ↦ h (inv_eq_iff_eq_inv.mp hc)]

/-- Coproduct of a Dirac delta: $\Delta(\delta_s) = \sum_{t \in G} \delta_{s t^{-1}} \otimes
\delta_t$. -/
theorem comul_delta (s : G) :
    Coalgebra.comul (R := ℂ) (delta s) = ∑ t : G, delta (s * t⁻¹) ⊗ₜ[ℂ] delta t := by
  let B₂ := (deltaBasis G).tensorProduct (deltaBasis G)
  refine B₂.ext_elem fun ⟨x, y⟩ ↦ ?_
  classical
  rw [← B₂.coord_apply, ← B₂.coord_apply, tensorBasis_coord_comul, map_sum]
  simp only [B₂, tensorBasis_coord_tmul, delta_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h : x * y = s
  · simp [eq_mul_inv_of_mul_eq h]
  · simp [h, show x ≠ s * y⁻¹ from fun hc ↦ h (eq_mul_inv_iff_mul_eq.mp hc)]

end GroupHopf
end GroupFunctionAlgebra

section GroupFunctionAlgebraEvaluations
variable {G : Type*} [Group G] [Fintype G]

/-- **Haar state evaluation on $C(G)$**: $\pi_{C(G)}(f) = |G|^{-1} \sum_{g \in G} f(g)$. -/
theorem CStarHopfAlgebra.haarState_groupFunctionAlgebra_apply (f : GroupFunctionAlgebra G) :
    CStarHopfAlgebra.haarState (GroupFunctionAlgebra G) f =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f g := by
  let L : GroupFunctionAlgebra G →ₗ[ℂ] ℂ :=
    { toFun := fun h ↦ (Fintype.card G : ℂ)⁻¹ * ∑ g : G, h g
      map_add' := fun _ _ ↦ by simp only [GroupFunctionAlgebra.add_apply, Finset.sum_add_distrib,
        mul_add]
      map_smul' := fun _ _ ↦ by simp only [GroupFunctionAlgebra.smul_apply, RingHom.id_apply,
        ← Finset.mul_sum, smul_eq_mul, mul_left_comm] }
  let φ : WeakDual ℂ (GroupFunctionAlgebra G) := StrongDual.toWeakDual L.toContinuousLinearMap
  have hφ1 : φ 1 = 1 := by
    change (Fintype.card G : ℂ)⁻¹ * ∑ _g : G, (1 : ℂ) = 1
    simp [show (Fintype.card G : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  have hL_inv :
      (WeakDual.toStrongDual φ : GroupFunctionAlgebra G →ₗ[ℂ] ℂ).IsLeftInvariantIntegral := by
    rw [LinearMap.isLeftInvariantIntegral_iff]
    intro h; ext x
    change (TensorProduct.rid ℂ _) (L.lTensor _
      (∑ a : G, ∑ b : G, h (a * b) • (GroupFunctionAlgebra.delta a ⊗ₜ[ℂ]
        GroupFunctionAlgebra.delta b))) x = (L h • (1 : GroupFunctionAlgebra G)) x
    have hL_delta (y : G) : L (GroupFunctionAlgebra.delta y) = (Fintype.card G : ℂ)⁻¹ := by
      change (Fintype.card G : ℂ)⁻¹ * ∑ g : G, GroupFunctionAlgebra.delta y g = _
      classical simp [GroupFunctionAlgebra.delta_apply]
    simp only [map_sum, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      GroupFunctionAlgebra.sum_apply, GroupFunctionAlgebra.smul_apply,
      GroupFunctionAlgebra.one_apply, hL_delta, mul_one]
    rw [Finset.sum_eq_single x]
    · simp only [GroupFunctionAlgebra.delta_self, mul_one, ← Finset.sum_mul]
      change (∑ b : G, h (x * b)) * (Fintype.card G : ℂ)⁻¹ = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, h g
      rw [mul_comm]; congr 1
      exact Equiv.sum_comp (Equiv.mulLeft x) (fun g ↦ h g)
    · intro a _ hax
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [GroupFunctionAlgebra.delta_of_ne hax.symm]
    · intro hx; exact False.elim (hx (Finset.mem_univ x))
  exact (DFunLike.congr_fun (CStarHopfAlgebra.eq_haarState_of_isLeftInvariantIntegral hφ1 hL_inv)
    f).symm

/-- **Haar projection of $C(G)$**: the Haar projection of `GroupFunctionAlgebra G` is $\delta_1$. -/
@[simp]
theorem CStarHopfAlgebra.haarProjection_groupFunctionAlgebra :
    CStarHopfAlgebra.haarProjection (GroupFunctionAlgebra G) = GroupFunctionAlgebra.delta 1 := by
  refine ((CStarHopfAlgebra.existsUnique_haarProjection (A := GroupFunctionAlgebra G)).unique
    ⟨isStarProjection_haarProjection,
      fun f ↦ ⟨mul_haarProjection f, haarProjection_mul f⟩, counit_haarProjection⟩
    ⟨GroupFunctionAlgebra.isStarProjection_delta 1, fun f ↦ ⟨?_, ?_⟩, by simp⟩)
  · ext g; classical by_cases hg : g = 1 <;> simp [GroupFunctionAlgebra.delta_apply, hg]
  · ext g; classical by_cases hg : g = 1 <;> simp [GroupFunctionAlgebra.delta_apply, hg, mul_comm]

/-- **Markov slice evaluation on $C(G)$**: $(T_\nu f)(y) = \sum_{x \in G} \nu(\delta_x)\,f(xy)$. -/
theorem CStarHopfAlgebra.markovSlice_groupFunctionAlgebra_apply
    (ν : WeakDual ℂ (GroupFunctionAlgebra G)) (f : GroupFunctionAlgebra G) (y : G) :
    CStarHopfAlgebra.markovSlice ν f y = ∑ x : G, ν (GroupFunctionAlgebra.delta x) * f (x * y) := by
  classical
  rw [CStarHopfAlgebra.markovSlice_apply_eq_lid, GroupFunctionAlgebra.comul_apply, map_sum,
    map_sum, GroupFunctionAlgebra.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [map_sum, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    GroupFunctionAlgebra.sum_apply, GroupFunctionAlgebra.smul_apply,
    GroupFunctionAlgebra.delta_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  exact mul_comm (f (x * y)) (ν (GroupFunctionAlgebra.delta x))

/-- **Convolution on Dirac deltas in $C(G)$**:
$(\mu \star \nu)(\delta_s) = \sum_{t \in G} \mu(\delta_{s t^{-1}})\,\nu(\delta_t)$. -/
theorem WeakDual.conv_groupFunctionAlgebra_delta
    (μ ν : WeakDual ℂ (GroupFunctionAlgebra G)) (s : G) :
    (μ.conv ν) (GroupFunctionAlgebra.delta s) =
      ∑ t : G, μ (GroupFunctionAlgebra.delta (s * t⁻¹)) * ν (GroupFunctionAlgebra.delta t) :=
  μ.conv_apply_repr ν ⟨Finset.univ, fun t ↦ GroupFunctionAlgebra.delta (s * t⁻¹),
    fun t ↦ GroupFunctionAlgebra.delta t, (GroupFunctionAlgebra.comul_delta s).symm⟩

namespace GroupFunctionAlgebra

/-- Every subgroup $H \le G$ determines a group-like $*$-projection `indicatorProj (H : Set G)` in
`GroupFunctionAlgebra G`. -/
theorem isGroupLikeProj_indicatorProj_subgroup (H : Subgroup G) :
    CStarHopfAlgebra.IsGroupLikeProj (indicatorProj (H : Set G)) := by
  let B₂ := (deltaBasis G).tensorProduct (deltaBasis G)
  refine ⟨isStarProjection_indicatorProj _, fun h0 ↦ one_ne_zero (α := ℂ) <| by
    simpa [indicatorProj_of_mem H.one_mem] using DFunLike.congr_fun h0 1,
    B₂.ext_elem fun ⟨x, y⟩ ↦ ?_⟩
  rw [← B₂.coord_apply, ← B₂.coord_apply]
  simp only [B₂, tensorBasis_coord_mul, tensorBasis_coord_comul, tensorBasis_coord_tmul,
    one_apply, one_mul]
  by_cases hy : y ∈ (H : Set G)
  · rw [indicatorProj_of_mem hy, mul_one, mul_one]
    have hxy : x * y ∈ (H : Set G) ↔ x ∈ (H : Set G) := H.mul_mem_cancel_right hy
    by_cases hx : x ∈ (H : Set G)
    · rw [indicatorProj_of_mem (hxy.mpr hx), indicatorProj_of_mem hx]
    · rw [indicatorProj_of_notMem (mt hxy.mp hx), indicatorProj_of_notMem hx]
  · rw [indicatorProj_of_notMem hy, mul_zero, mul_zero]

/-- **Kawada--Itô subgroup characterization of group-like projections on $C(G)$**: an element
$p \in C(G)$ is a group-like projection if and only if $p = \mathbf{1}_H$ for a (unique) subgroup
$H \le G$. -/
theorem isGroupLikeProj_iff_exists_subgroup {p : GroupFunctionAlgebra G} :
    CStarHopfAlgebra.IsGroupLikeProj p ↔ ∃ H : Subgroup G, p = indicatorProj (H : Set G) := by
  refine ⟨fun hp ↦ ?_, fun ⟨H, hH⟩ ↦ hH ▸ isGroupLikeProj_indicatorProj_subgroup H⟩
  have habsorb (x y : G) : p (x * y) * p y = p x * p y := by
    simpa only [tensorBasis_coord_mul, tensorBasis_coord_comul, tensorBasis_coord_tmul,
      one_apply, one_mul] using
      congrArg (((deltaBasis G).tensorProduct (deltaBasis G)).coord (x, y)) hp.comul_mul_one_tmul
  have hp1 : p 1 = 1 := counit_apply p ▸ hp.counit_eq_one
  refine ⟨{ carrier := {g : G | p g = 1}
            one_mem' := hp1
            mul_mem' := fun {x y} hx hy ↦ ?_
            inv_mem' := fun {x} hx ↦ ?_ },
    eq_indicatorProj_of_isStarProjection hp.isStarProjection⟩
  · have h := habsorb x y; rwa [hx, hy, mul_one, mul_one] at h
  · have h := habsorb x⁻¹ x; rwa [inv_mul_cancel, hp1, hx, mul_one, mul_one, eq_comm] at h

end GroupFunctionAlgebra
end GroupFunctionAlgebraEvaluations

end
end
