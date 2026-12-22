module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback
public import PaperLib.AlgebraicGeometry.Divisor.Pullback.Cartier
public import PaperLib.AlgebraicGeometry.Divisor.Pullback.RatCartier
public import PaperLib.AlgebraicGeometry.Divisor.Pullback.RatWeil
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Hartogs
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Localization
public import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.RamificationIdx.Basic

import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.RamificationIdx.Normal
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.OrderOfVanishing

/-!
# Ramified Pullback and Residue-Weighted Pushforward of Weil Divisors

Contravariant pullback and covariant pushforward of Weil divisors on schemes operate at the level
of codimension-one points:

1. **Codimension-one fiber finiteness and ramified pullback**: on a Noetherian integral scheme $X$,
   every proper closed subset $Z \subsetneq X$ contains only finitely many codimension-one points;
   hence for any dominant morphism $f : X \to Y$ of integral schemes with $X$ Noetherian, every
   codimension-one fiber $f_{(1)}^{-1}(y) = \{x \in X^{(1)} \mid f(x) = y\}$ is finite. Weighting
   each preimage point $x$ by its local stalk ramification index
   $e_x(f) = e(\mathcal{O}_{X,x} / \mathcal{O}_{Y,f(x)})$ defines the ramified pullback
   homomorphism $f^* : \mathrm{Div}(Y) \to \mathrm{Div}(X)$.
2. **Residue-weighted Weil pushforward**: along any morphism $f : X \to Y$ preserving
   codimension-one points, weighting each prime divisor $[x]$ by its residue-field extension degree
   $[\kappa(x) : \kappa(f(x))]$ defines the functorial pushforward homomorphism
   $f_* : \mathrm{Div}(X) \to \mathrm{Div}(Y)$.
3. **Flat pullback compatibility, class-group descent, and Cartier comparison**: any flat morphism
   $f : X \to Y$ between integral schemes is automatically dominant by going-down; when $X$ and $Y$
   are Noetherian and normal, every $x \in X^{(1)}$ maps either to $\eta_Y$ or into $Y^{(1)}$ with
   flat injective local DVR homomorphism $\mathcal{O}_{Y,f(x)} \to \mathcal{O}_{X,x}$ satisfying
   $\mathfrak{m}_{f(x)} \mathcal{O}_{X,x} = \mathfrak{m}_x^{e_x(f)}$ and $e_x(f) > 0$. Consequently
   $f^*(\mathrm{div}_Y(g)) = \mathrm{div}_X(f^* g)$, so $f^*$ descends functorially to
   $\mathrm{Cl}(Y) \to \mathrm{Cl}(X)$, agrees with open restriction on open immersions, and
   commutes with Cartier divisor pullback.

## Main declarations

- `AlgebraicGeometry.instIsDominantOfFlat`: automatic dominance of flat morphisms between integral
  schemes.
- `AlgebraicGeometry.Scheme.Hom.ramificationIdxAt_eq_toNat_length_fiberMaximalIdeal`,
  `AlgebraicGeometry.Scheme.Hom.fiberMultiplicity_eq_ramificationIdxAt_of_maximal`,
  `AlgebraicGeometry.Scheme.Hom.ramificationIdxAt_of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.Hom.ramificationIdxAt_id`: fiber-length comparison and open-immersion
  normalization for `AlgebraicGeometry.Scheme.Hom.ramificationIdxAt`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.finite_codimensionOnePoint_of_isClosed_of_ne_univ`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.codimOneFiber`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.finite_codimOneFiber`: finiteness of codimension-one
  points in proper closed subsets and of codimension-one fibers.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ramifiedPullback`: ramified Weil pullback
  $\mathrm{Div}(Y) \to \mathrm{Div}(X)$ with `coeff_ramifiedPullback`, `ramifiedPullback_ofPoint`,
  `ramifiedPullback_mono`, `ramifiedPullback_id`, `ramifiedPullback_comp_of_flat`, and
  `ramifiedPullback_opens_ι`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.pushforward`: residue-weighted Weil pushforward
  $\mathrm{Div}(X) \to \mathrm{Div}(Y)$ with `pushforward_ofPoint`, `coeff_pushforward`,
  `pushforward_mono`, `pushforward_id`, and `pushforward_comp`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.apply_eq_genericPoint_or_coheight_eq_one_of_flat`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ramificationIdxAt_pos_of_coheight_eq_one`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.flat_stalkMap_dvr_and_maximalIdeal_pow`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ramifiedPullback_principalDivisor`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.flatClassGroupPullback`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.toWeilDivisor_pullback_eq_ramifiedPullback`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing Opposite Order TopologicalSpace

universe u

namespace AlgebraicGeometry

section FlatDominant

/-- Any flat morphism between integral schemes is dominant: going-down lifts the specialization
`genericPoint Y ⤳ f (genericPoint X)` to a generization of `genericPoint X`, which must equal
`genericPoint X`. -/
instance instIsDominantOfFlat {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [Flat f] : IsDominant f :=
  isDominant_iff_genericPoint_eq.mpr f.genericPoint_eq_of_flat

end FlatDominant

namespace Scheme.Hom

section RamificationIdxAt

variable {X Y : Scheme.{u}}

/-- `f.ramificationIdxAt x` equals the `toNat` of the $\mathcal{O}_{X,x}$-module length of the
fiber local ring $\mathcal{O}_{X,x} / \mathfrak{m}_{f(x)} \mathcal{O}_{X,x}$. -/
theorem ramificationIdxAt_eq_toNat_length_fiberMaximalIdeal (f : X ⟶ Y) (x : X) :
    f.ramificationIdxAt x =
      (Module.length (X.presheaf.stalk x)
        (X.presheaf.stalk x ⧸ f.fiberMaximalIdeal x)).toNat := by
  let S := X.presheaf.stalk x
  let R := Y.presheaf.stalk (f x)
  let _ : Algebra R S := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  rw [f.ramificationIdxAt_def, f.fiberMaximalIdeal_def, Ideal.ramificationIdx_def]
  have hunder : (maximalIdeal S).under R = maximalIdeal R := maximalIdeal_comap (algebraMap R S)
  rw [hunder]
  let e : S ≃+* Localization.AtPrime (maximalIdeal S) :=
    (algEquivLocalizationAtMaximalIdeal R S).toRingEquiv
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.symm (e : S →+* Localization.AtPrime (maximalIdeal S)) e.symm
  let I₁ : Ideal S := (maximalIdeal R).map (algebraMap R S)
  let I₂ : Ideal (Localization.AtPrime (maximalIdeal S)) :=
    (maximalIdeal R).map (algebraMap R (Localization.AtPrime (maximalIdeal S)))
  have hmap : I₁.map e.toRingHom = I₂ := by
    dsimp [I₁, I₂]
    rw [Ideal.map_map]
    congr 1; ext r
    exact algEquivLocalizationAtMaximalIdeal_apply R S (algebraMap R S r)
  have hlen : Module.length (Localization.AtPrime (maximalIdeal S))
      (Localization.AtPrime (maximalIdeal S) ⧸ I₂) = Module.length S (S ⧸ I₁) :=
    ((Submodule.Quotient.equiv I₁ I₂ e.toSemilinearEquiv (by
      ext z
      rw [Submodule.mem_map, ← hmap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
      rfl)).toLinearMap.length_eq_of_bijective (LinearEquiv.bijective _)).symm
  exact congrArg ENat.toNat hlen

/-- At any specialization-maximal point $x$ of its schematic fiber $f^{-1}(f(x))$, the fiber
multiplicity $m_f(x)$ agrees with the local stalk ramification index $e_x(f)$. -/
theorem fiberMultiplicity_eq_ramificationIdxAt_of_maximal (f : X ⟶ Y) {x : X}
    (hx : Maximal (fun z : X ↦ f z = f x) x) :
    f.fiberMultiplicity x = f.ramificationIdxAt x :=
  (f.fiberMultiplicity_of_maximal hx).trans
    (f.ramificationIdxAt_eq_toNat_length_fiberMaximalIdeal x).symm

/-- Along an open immersion $j : X \hookrightarrow Y$, every local stalk ramification index equals
$1$. -/
@[simp, grind =]
theorem ramificationIdxAt_of_isOpenImmersion (j : X ⟶ Y) [IsOpenImmersion j] (x : X) :
    j.ramificationIdxAt x = 1 := by
  have hmax : Maximal (fun z : X ↦ j z = j x) x :=
    ⟨rfl, fun _ hjz _ ↦ le_of_eq (j.isOpenEmbedding.injective hjz)⟩
  rw [← j.fiberMultiplicity_eq_ramificationIdxAt_of_maximal hmax,
    j.fiberMultiplicity_of_isOpenImmersion x]

/-- Every point has local stalk ramification index $1$ along the identity morphism
$\mathrm{id}_X$. -/
@[grind =]
theorem ramificationIdxAt_id (x : X) : ramificationIdxAt (𝟙 X) x = 1 :=
  ramificationIdxAt_of_isOpenImmersion (𝟙 X) x

end RamificationIdxAt

end Scheme.Hom

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

noncomputable section

namespace SchemeWeilDivisor

/-! ### Part 1: Codimension-One Fiber Finiteness, Ramified Pullback, and Pushforward -/

section CodimensionOneFiniteness

/-- On a Noetherian integral scheme $X$, any proper closed subset $Z \subsetneq X$ (characterized
by $Z \neq X$) contains only finitely many codimension-one points: for every $x \in X^{(1)}$ with
$x \in Z$, $\overline{\{x\}} \subseteq Z$ lies in one of the finitely many irreducible components
of $Z$, whose generic point $\eta$ satisfies $x \le \eta < \eta_X$ and hence $x = \eta$ by
$\mathrm{codim}_X(x) = 1$. -/
theorem finite_codimensionOnePoint_of_isClosed_of_ne_univ {X : Scheme.{u}}
    [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] {Z : Set X}
    (hZ : IsClosed Z) (hne : Z ≠ Set.univ) :
    {x : CodimensionOnePoint X | (x : X) ∈ Z}.Finite := by
  have : QuasiSober Z := hZ.isClosedEmbedding_subtypeVal.quasiSober
  have hcl : closure Z ≠ Set.univ := by rwa [hZ.closure_eq]
  exact ((NoetherianSpace.finite_coheight_one_of_closure_ne_univ hcl).preimage
    Subtype.val_injective.injOn).subset fun x hx ↦ ⟨hx, x.property⟩

/-- Variant of `finite_codimensionOnePoint_of_isClosed_of_ne_univ` stated via
`genericPoint X ∉ Z`. -/
theorem finite_codimensionOnePoint_of_isClosed_of_genericPoint_notMem {X : Scheme.{u}}
    [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] {Z : Set X}
    (hZ : IsClosed Z) (hη : genericPoint X ∉ Z) :
    {x : CodimensionOnePoint X | (x : X) ∈ Z}.Finite :=
  finite_codimensionOnePoint_of_isClosed_of_ne_univ hZ fun huniv ↦ hη (huniv ▸ Set.mem_univ _)

/-- The codimension-one fiber $f_{(1)}^{-1}(y) := \{x \in X^{(1)} \mid f(x) = y\}$ of a morphism
$f : X \to Y$ above $y \in Y^{(1)}$. -/
def codimOneFiber {X Y : Scheme.{u}} (f : X ⟶ Y) (y : CodimensionOnePoint Y) :
    Set (CodimensionOnePoint X) :=
  {x : CodimensionOnePoint X | f x.val = y.val}

/-- Definitional unfolding of `SchemeWeilDivisor.codimOneFiber`. -/
theorem codimOneFiber_def {X Y : Scheme.{u}} (f : X ⟶ Y) (y : CodimensionOnePoint Y) :
    codimOneFiber f y = {x : CodimensionOnePoint X | f x.val = y.val} := rfl

/-- Membership characterization for `codimOneFiber f y`. -/
@[simp, grind =]
theorem mem_codimOneFiber_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (y : CodimensionOnePoint Y)
    (x : CodimensionOnePoint X) :
    x ∈ codimOneFiber f y ↔ f x.val = y.val := Iff.rfl

/-- **Codimension-one fiber finiteness.** Along any dominant morphism $f : X \to Y$ of integral
schemes with $X$ Noetherian, the codimension-one fiber $\{x \in X^{(1)} \mid f(x) = y\}$ over every
$y \in Y^{(1)}$ is finite: $\overline{\{y\}}$ misses $\eta_Y$, so $f^{-1}(\overline{\{y\}})$ is a
proper closed subset of $X$ containing every $x \in X^{(1)}$ with $f(x) = y$. -/
theorem finite_codimOneFiber {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian X] (f : X ⟶ Y) [IsDominant f]
    (y : CodimensionOnePoint Y) :
    (codimOneFiber f y).Finite := by
  have hηY : genericPoint Y ∉ closure ({y.val} : Set Y) := by
    intro hmem
    have hspec : y.val ⤳ genericPoint Y := specializes_iff_mem_closure.mpr hmem
    have heq : y.val = genericPoint Y := (hspec.antisymm (genericPoint_specializes y.val)).eq
    have hy0 : coheight y.val = 0 := by
      rw [heq, coheight_eq_zero]
      exact Scheme.isMax_genericPoint
    exact zero_ne_one (hy0.symm.trans y.property)
  have hZ : IsClosed (f ⁻¹' closure ({y.val} : Set Y)) :=
    isClosed_closure.preimage f.continuous
  have hηX : genericPoint X ∉ f ⁻¹' closure ({y.val} : Set Y) := by
    rw [Set.mem_preimage, f.genericPoint_eq_of_isDominant]
    exact hηY
  refine (finite_codimensionOnePoint_of_isClosed_of_genericPoint_notMem hZ hηX).subset ?_
  intro x hx
  change f x.val ∈ closure ({y.val} : Set Y)
  rw [(mem_codimOneFiber_iff f y x).mp hx]
  exact subset_closure rfl

end CodimensionOneFiniteness

section RamifiedPullback

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [AlgebraicGeometry.IsNoetherian X]

/-- Prime-divisor ramified pullback: sends $y \in Y^{(1)}$ to
$\sum_{x \in f_{(1)}^{-1}(y)} e_x(f)\,[x] \in \mathrm{Div}(X)$. -/
def ramifiedPullbackPrime (f : X ⟶ Y) [IsDominant f] (y : CodimensionOnePoint Y) :
    SchemeWeilDivisor X :=
  ∑ x ∈ (finite_codimOneFiber f y).toFinset,
    (f.ramificationIdxAt x.val : ℤ) • WeilDivisor.ofPoint x

/-- Definitional unfolding of `SchemeWeilDivisor.ramifiedPullbackPrime`. -/
theorem ramifiedPullbackPrime_def (f : X ⟶ Y) [IsDominant f] (y : CodimensionOnePoint Y) :
    ramifiedPullbackPrime f y =
      ∑ x ∈ (finite_codimOneFiber f y).toFinset,
        (f.ramificationIdxAt x.val : ℤ) • WeilDivisor.ofPoint x := rfl

/-- At a codimension-one point $x \in X^{(1)}$ lying over $y$, the coefficient of
`ramifiedPullbackPrime f y` is the local ramification index $e_x(f)$. -/
@[simp, grind =]
theorem coeff_ramifiedPullbackPrime_eq (f : X ⟶ Y) [IsDominant f]
    (y : CodimensionOnePoint Y) {x : CodimensionOnePoint X} (hxy : f x.val = y.val) :
    WeilDivisor.coeff (ramifiedPullbackPrime f y) x = (f.ramificationIdxAt x.val : ℤ) := by
  change (ramifiedPullbackPrime f y) x = _
  rw [ramifiedPullbackPrime_def, sum_apply, Finset.sum_eq_single x]
  · change WeilDivisor.coeff ((f.ramificationIdxAt x.val : ℤ) • WeilDivisor.ofPoint x) x = _
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
  · intro x' _ hx'
    change WeilDivisor.coeff ((f.ramificationIdxAt x'.val : ℤ) • WeilDivisor.ofPoint x') x = 0
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hx'.symm, mul_zero]
  · intro hxnot
    exact False.elim (hxnot ((finite_codimOneFiber f y).mem_toFinset.mpr hxy))

/-- At a codimension-one point $x \in X^{(1)}$ not lying over $y$, the coefficient of
`ramifiedPullbackPrime f y` vanishes. -/
@[simp, grind =]
theorem coeff_ramifiedPullbackPrime_of_ne (f : X ⟶ Y) [IsDominant f]
    (y : CodimensionOnePoint Y) {x : CodimensionOnePoint X} (hxy : f x.val ≠ y.val) :
    WeilDivisor.coeff (ramifiedPullbackPrime f y) x = 0 := by
  change (ramifiedPullbackPrime f y) x = 0
  rw [ramifiedPullbackPrime_def, sum_apply]
  refine Finset.sum_eq_zero fun x' hx' ↦ ?_
  have hfx' : f x'.val = y.val := (finite_codimOneFiber f y).mem_toFinset.mp hx'
  have hne : x ≠ x' := fun h ↦ hxy (h ▸ hfx')
  change WeilDivisor.coeff ((f.ramificationIdxAt x'.val : ℤ) • WeilDivisor.ofPoint x') x = 0
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]

/-- **Ramified pullback of Weil divisors.** Along a dominant morphism $f : X \to Y$ of integral
schemes with $X$ Noetherian, the $\mathbb{Z}$-linear extension sending each prime divisor $[y]$
($y \in Y^{(1)}$) to $\sum_{x \in X^{(1)}, f(x) = y} e_x(f)\,[x]$. -/
def ramifiedPullback (f : X ⟶ Y) [IsDominant f] :
    SchemeWeilDivisor Y →+ SchemeWeilDivisor X :=
  (Finsupp.linearCombination ℤ (ramifiedPullbackPrime f)).toAddMonoidHom

/-- Definitional unfolding of `SchemeWeilDivisor.ramifiedPullback`. -/
theorem ramifiedPullback_def (f : X ⟶ Y) [IsDominant f] :
    ramifiedPullback f =
      (Finsupp.linearCombination ℤ (ramifiedPullbackPrime f)).toAddMonoidHom := rfl

/-- Evaluation of `ramifiedPullback f` on a prime Weil divisor `[y]`. -/
@[simp, grind =]
theorem ramifiedPullback_ofPoint (f : X ⟶ Y) [IsDominant f] (y : CodimensionOnePoint Y) :
    ramifiedPullback f (WeilDivisor.ofPoint y) =
      ∑ x ∈ (finite_codimOneFiber f y).toFinset,
        (f.ramificationIdxAt x.val : ℤ) • WeilDivisor.ofPoint x := by
  have hsingle : WeilDivisor.ofPoint y = Finsupp.single y (1 : ℤ) := by
    simpa only [one_smul] using (WeilDivisor.single_eq_zsmul_ofPoint y 1).symm
  rw [ramifiedPullback_def]
  change (Finsupp.linearCombination ℤ (ramifiedPullbackPrime f)) (WeilDivisor.ofPoint y) = _
  rw [hsingle, Finsupp.linearCombination_single, one_smul, ramifiedPullbackPrime_def]

/-- Coefficient formula for `ramifiedPullback f D` at a codimension-one point $x \in X^{(1)}$. -/
@[simp, grind =]
theorem coeff_ramifiedPullback [DecidablePred fun z : Y ↦ coheight z = 1]
    (f : X ⟶ Y) [IsDominant f] (D : SchemeWeilDivisor Y) (x : CodimensionOnePoint X) :
    WeilDivisor.coeff (ramifiedPullback f D) x =
      if h : coheight (f x.val) = 1 then
        (f.ramificationIdxAt x.val : ℤ) * WeilDivisor.coeff D ⟨f x.val, h⟩
      else 0 := by
  change (Finsupp.linearCombination ℤ (ramifiedPullbackPrime f) D) x = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_apply]
  by_cases h : coheight (f x.val) = 1
  · rw [dite_eq_left h]
    let y₀ : CodimensionOnePoint Y := ⟨f x.val, h⟩
    by_cases hy₀ : y₀ ∈ D.support
    · rw [Finset.sum_eq_single y₀]
      · change (D y₀ • ramifiedPullbackPrime f y₀) x = _
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        change D y₀ * WeilDivisor.coeff (ramifiedPullbackPrime f y₀) x = _
        rw [coeff_ramifiedPullbackPrime_eq f y₀ rfl, mul_comm]
        rfl
      · intro y _ hyne
        have hfx : f x.val ≠ y.val := fun heq ↦ hyne (Subtype.ext heq.symm)
        change (D y • ramifiedPullbackPrime f y) x = 0
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        change D y * WeilDivisor.coeff (ramifiedPullbackPrime f y) x = 0
        rw [coeff_ramifiedPullbackPrime_of_ne f y hfx, mul_zero]
      · intro hnot; exact False.elim (hnot hy₀)
    · have hDy₀ : WeilDivisor.coeff D y₀ = 0 := Finsupp.notMem_support_iff.mp hy₀
      rw [hDy₀, mul_zero]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hyne : y ≠ y₀ := fun heq ↦ hy₀ (heq ▸ hy)
      have hfx : f x.val ≠ y.val := fun heq ↦ hyne (Subtype.ext heq.symm)
      change (D y • ramifiedPullbackPrime f y) x = 0
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      change D y * WeilDivisor.coeff (ramifiedPullbackPrime f y) x = 0
      rw [coeff_ramifiedPullbackPrime_of_ne f y hfx, mul_zero]
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hfx : f x.val ≠ y.val := fun heq ↦ h (heq ▸ y.property)
    change (D y • ramifiedPullbackPrime f y) x = 0
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change D y * WeilDivisor.coeff (ramifiedPullbackPrime f y) x = 0
    rw [coeff_ramifiedPullbackPrime_of_ne f y hfx, mul_zero]

/-- Pointwise evaluation of `ramifiedPullback f D` at a point $x \in X^{(1)}$ whose image has
codimension one. -/
theorem coeff_ramifiedPullback_of_coheight_eq_one (f : X ⟶ Y) [IsDominant f]
    (D : SchemeWeilDivisor Y) {x : CodimensionOnePoint X} (h : coheight (f x.val) = 1) :
    WeilDivisor.coeff (ramifiedPullback f D) x =
      (f.ramificationIdxAt x.val : ℤ) * WeilDivisor.coeff D ⟨f x.val, h⟩ := by
  classical
  rw [coeff_ramifiedPullback, dite_eq_left h]

/-- Pointwise evaluation of `ramifiedPullback f D` at a point $x \in X^{(1)}$ whose image does not
have codimension one. -/
theorem coeff_ramifiedPullback_of_coheight_ne_one (f : X ⟶ Y) [IsDominant f]
    (D : SchemeWeilDivisor Y) {x : CodimensionOnePoint X} (h : coheight (f x.val) ≠ 1) :
    WeilDivisor.coeff (ramifiedPullback f D) x = 0 := by
  classical
  rw [coeff_ramifiedPullback, dite_eq_right h]

/-- Monotonicity of `ramifiedPullback`: because $e_x(f) \ge 0$, `ramifiedPullback f` preserves
inequalities of Weil divisors. -/
@[gcongr]
theorem ramifiedPullback_mono (f : X ⟶ Y) [IsDominant f]
    {D₁ D₂ : SchemeWeilDivisor Y} (h : D₁ ≤ D₂) :
    ramifiedPullback f D₁ ≤ ramifiedPullback f D₂ := fun x ↦ by
  classical
  change WeilDivisor.coeff (ramifiedPullback f D₁) x ≤
    WeilDivisor.coeff (ramifiedPullback f D₂) x
  rw [coeff_ramifiedPullback, coeff_ramifiedPullback]
  split_ifs with hfx
  · exact mul_le_mul_of_nonneg_left (h ⟨f x.val, hfx⟩) (Int.natCast_nonneg _)
  · exact le_rfl

/-- Effectivity preservation for `ramifiedPullback`: $0 \le D \implies 0 \le f^* D$. -/
theorem ramifiedPullback_nonneg (f : X ⟶ Y) [IsDominant f]
    {D : SchemeWeilDivisor Y} (hD : 0 ≤ D) :
    0 ≤ ramifiedPullback f D := by
  simpa only [map_zero] using ramifiedPullback_mono f hD

/-- Along the identity morphism $\mathrm{id}_X$, `ramifiedPullback` is the identity homomorphism. -/
@[simp, grind =]
theorem ramifiedPullback_id :
    ramifiedPullback (𝟙 X) = AddMonoidHom.id (SchemeWeilDivisor X) := by
  refine AddMonoidHom.ext fun D ↦ ?_
  ext x
  rw [coeff_ramifiedPullback_of_coheight_eq_one (𝟙 X) D x.property, Scheme.Hom.ramificationIdxAt_id,
    Nat.cast_one, one_mul, AddMonoidHom.id_apply]
  rfl

/-- Along the open immersion $U.\iota : U \hookrightarrow X$ of a nonempty open subscheme,
`ramifiedPullback U.ι` coincides with open restriction `restrictOpen U`. -/
theorem ramifiedPullback_opens_ι (U : X.Opens) [Nonempty U] (D : SchemeWeilDivisor X) :
    ramifiedPullback U.ι D = restrictOpen U D := by
  ext u
  have hu1 : coheight (U.ι u.val) = 1 := (coheight_eq_of_isOpenImmersion U.ι).trans u.property
  rw [coeff_ramifiedPullback_of_coheight_eq_one U.ι D hu1, coeff_restrictOpen,
    Scheme.Hom.ramificationIdxAt_of_isOpenImmersion, Nat.cast_one, one_mul]
  exact congrArg (WeilDivisor.coeff D)
    (Subtype.ext (CodimensionOnePoint.coe_mapOfIsOpenImmersion U.ι u).symm)

end RamifiedPullback

section Pushforward

variable {X Y Z : Scheme.{u}}

/-- **Residue-weighted Weil divisor pushforward.** Along any morphism $f : X \to Y$ sending
codimension-one points into codimension-one points, $f_* : \mathrm{Div}(X) \to \mathrm{Div}(Y)$
extends $[x] \mapsto [\kappa(x) : \kappa(f(x))]\,[f_{(1)}(x)]$ $\mathbb{Z}$-linearly. -/
def pushforward (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) :
    SchemeWeilDivisor X →+ SchemeWeilDivisor Y :=
  (Finsupp.linearCombination ℤ fun x : CodimensionOnePoint X ↦
    (f.residueDegree x.val : ℤ) • WeilDivisor.ofPoint (f.codimensionOneMap hf x)).toAddMonoidHom

/-- Definitional unfolding of `SchemeWeilDivisor.pushforward`. -/
theorem pushforward_def (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1) :
    pushforward f hf =
      (Finsupp.linearCombination ℤ fun x : CodimensionOnePoint X ↦
        (f.residueDegree x.val : ℤ) •
          WeilDivisor.ofPoint (f.codimensionOneMap hf x)).toAddMonoidHom := rfl

/-- Evaluation of `pushforward f hf` on a prime Weil divisor `[x]`. -/
@[simp, grind =]
theorem pushforward_ofPoint (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    (x : CodimensionOnePoint X) :
    pushforward f hf (WeilDivisor.ofPoint x) =
      (f.residueDegree x.val : ℤ) • WeilDivisor.ofPoint ⟨f x.val, hf x.val x.property⟩ := by
  have hsingle : WeilDivisor.ofPoint x = Finsupp.single x (1 : ℤ) := by
    simpa only [one_smul] using (WeilDivisor.single_eq_zsmul_ofPoint x 1).symm
  have hpt : f.codimensionOneMap hf x = ⟨f x.val, hf x.val x.property⟩ :=
    Subtype.ext (f.codimensionOneMap_apply hf x)
  rw [pushforward_def]
  change (Finsupp.linearCombination ℤ fun z : CodimensionOnePoint X ↦
    (f.residueDegree z.val : ℤ) • WeilDivisor.ofPoint (f.codimensionOneMap hf z))
    (WeilDivisor.ofPoint x) = _
  rw [hsingle, Finsupp.linearCombination_single, one_smul, hpt]

/-- Coefficient of `pushforward f hf D` at $y \in Y^{(1)}$ as a finite sum over `D.support`. -/
theorem coeff_pushforward [DecidableEq Y] (f : X ⟶ Y)
    (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    (D : SchemeWeilDivisor X) (y : CodimensionOnePoint Y) :
    WeilDivisor.coeff (pushforward f hf D) y =
      ∑ x ∈ D.support with f x.val = y.val,
        (f.residueDegree x.val : ℤ) * WeilDivisor.coeff D x := by
  change ((Finsupp.linearCombination ℤ fun x : CodimensionOnePoint X ↦
    (f.residueDegree x.val : ℤ) • WeilDivisor.ofPoint (f.codimensionOneMap hf x)) D) y = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (D x • ((f.residueDegree x.val : ℤ) • WeilDivisor.ofPoint
      (f.codimensionOneMap hf x))) y = _
  rw [FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hxy : f x.val = y.val
  · have heq : f.codimensionOneMap hf x = y :=
      Subtype.ext ((f.codimensionOneMap_apply hf x).trans hxy)
    rw [ite_eq_left hxy, heq]
    change D x * ((f.residueDegree x.val : ℤ) * WeilDivisor.coeff (WeilDivisor.ofPoint y) y) = _
    rw [WeilDivisor.coeff_ofPoint_self, mul_one, mul_comm]
    rfl
  · have hne : y ≠ f.codimensionOneMap hf x := fun heq ↦
      hxy ((f.codimensionOneMap_apply hf x).symm.trans (congrArg Subtype.val heq).symm)
    rw [ite_eq_right hxy]
    change D x * ((f.residueDegree x.val : ℤ) * WeilDivisor.coeff (WeilDivisor.ofPoint _) y) = 0
    rw [WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero, mul_zero]

/-- Monotonicity of `SchemeWeilDivisor.pushforward`. -/
@[gcongr]
theorem pushforward_mono (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    {D₁ D₂ : SchemeWeilDivisor X} (h : D₁ ≤ D₂) :
    pushforward f hf D₁ ≤ pushforward f hf D₂ := by
  classical
  have hsub : 0 ≤ D₂ - D₁ := sub_nonneg.mpr h
  have hnonneg : 0 ≤ pushforward f hf (D₂ - D₁) := fun y ↦ by
    change 0 ≤ WeilDivisor.coeff (pushforward f hf (D₂ - D₁)) y
    rw [coeff_pushforward]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (Int.natCast_nonneg _) (hsub x)
  rwa [map_sub, sub_nonneg] at hnonneg

/-- Effectivity preservation for `SchemeWeilDivisor.pushforward`. -/
theorem pushforward_nonneg (f : X ⟶ Y) (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    {D : SchemeWeilDivisor X} (hD : 0 ≤ D) :
    0 ≤ pushforward f hf D := by
  simpa only [map_zero] using pushforward_mono f hf hD

/-- Identity functoriality of `SchemeWeilDivisor.pushforward`. -/
@[simp, grind =]
theorem pushforward_id :
    pushforward (𝟙 X) (fun x hx ↦ by simpa using hx) = AddMonoidHom.id (SchemeWeilDivisor X) := by
  refine AddMonoidHom.ext fun D ↦ ?_
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single x n =>
      rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, pushforward_ofPoint,
        Scheme.Hom.residueDegree_id, Nat.cast_one, one_smul, AddMonoidHom.id_apply]
      rfl

/-- Composition functoriality $(g \circ f)_* = g_* \circ f_*$ of `SchemeWeilDivisor.pushforward`. -/
@[simp, grind =]
theorem pushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ x : X, coheight x = 1 → coheight (f x) = 1)
    (hg : ∀ y : Y, coheight y = 1 → coheight (g y) = 1) :
    pushforward (f ≫ g) (fun x hx ↦ by simpa using hg (f x) (hf x hx)) =
      (pushforward g hg).comp (pushforward f hf) := by
  refine AddMonoidHom.ext fun D ↦ ?_
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single x n =>
      rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, AddMonoidHom.comp_apply,
        map_zsmul, map_zsmul, pushforward_ofPoint, pushforward_ofPoint, map_zsmul,
        pushforward_ofPoint, Scheme.Hom.residueDegree_comp, Nat.cast_mul, mul_comm, mul_smul]
      rfl

end Pushforward


/-! ### Part 2: Flat Pullback Compatibility, Descent to Class Groups, and Cartier Comparison -/

section FlatPullbackDescent

private lemma ord_stalk_dvr {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    {z : Z} (hz : coheight z = 1) [IsDiscreteValuationRing (Z.presheaf.stalk z)]
    (c : Z.presheaf.stalk z) :
    Z.ord (algebraMap (Z.presheaf.stalk z) Z.functionField c) z =
      ((IsDiscreteValuationRing.addVal (Z.presheaf.stalk z) c).toNat : ℤ) := by
  rw [Scheme.ord_algebraMap_stalk hz, Ring.ord_eq_addVal]

/-- Along any flat morphism $f : X \to Y$ between locally Noetherian schemes, every point of
codimension one in $X$ has image of codimension at most one in $Y$. -/
theorem coheight_apply_le_one_of_flat {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [Flat f] {x : X} (hx : coheight x = 1) :
    coheight (f x) ≤ 1 := by
  have hdim := f.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap f) x
  rw [hx] at hdim
  exact le_self_add.trans_eq hdim.symm

/-- **Flat codimension-one dichotomy.** Along a flat morphism $f : X \to Y$ between locally
Noetherian schemes with $Y$ integral, every codimension-one point $x \in X^{(1)}$ maps either to
the generic point $\eta_Y$ or to a codimension-one point $f(x) \in Y^{(1)}$. -/
theorem apply_eq_genericPoint_or_coheight_eq_one_of_flat {X Y : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Flat f] (x : CodimensionOnePoint X) :
    f x.val = genericPoint Y ∨ coheight (f x.val) = 1 := by
  have hle : coheight (f x.val) ≤ 1 := coheight_apply_le_one_of_flat f x.property
  by_cases h0 : coheight (f x.val) = 0
  · left
    exact Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp h0)
  · right
    exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr h0)

/-- Positivity $e_x(f) > 0$ at any $x \in X^{(1)}$ mapping to $f(x) \in Y^{(1)}$ along a dominant
morphism from a locally Noetherian normal integral scheme to a reduced scheme (in particular any
flat morphism between locally Noetherian normal integral schemes). -/
theorem ramificationIdxAt_pos_of_coheight_eq_one {X Y : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormalScheme X] [IsReduced Y] (f : X ⟶ Y) [IsDominant f]
    {x : X} (hx : coheight x = 1) (hy : coheight (f x) = 1) :
    0 < f.ramificationIdxAt x := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hpow := f.map_maximalIdeal_eq_pow_ramificationIdxAt x hx (by rw [hy]; exact one_ne_zero)
  rw [h0, pow_zero, Ideal.one_eq_top] at hpow
  exact (IsLocalRing.map_maximalIdeal_lt_top (f.stalkMap x).hom).ne hpow

/-- Local DVR extension, flatness, injectivity, maximal-ideal power, and positive ramification
index for a flat morphism $f : X \to Y$ between locally Noetherian normal integral schemes at
$x \in X^{(1)}$ with $\mathrm{codim}_Y(f(x)) = 1$. -/
theorem flat_stalkMap_dvr_and_maximalIdeal_pow {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsNormalScheme X] [IsNormalScheme Y] (f : X ⟶ Y) [Flat f]
    (x : CodimensionOnePoint X) (hy : coheight (f x.val) = 1) :
    IsDiscreteValuationRing (Y.presheaf.stalk (f x.val)) ∧
      IsDiscreteValuationRing (X.presheaf.stalk x.val) ∧
      (f.stalkMap x.val).hom.Flat ∧
      IsLocalHom (f.stalkMap x.val).hom ∧
      Function.Injective (f.stalkMap x.val) ∧
      (maximalIdeal (Y.presheaf.stalk (f x.val))).map (f.stalkMap x.val).hom =
        maximalIdeal (X.presheaf.stalk x.val) ^ f.ramificationIdxAt x.val ∧
      0 < f.ramificationIdxAt x.val :=
  ⟨IsNormalScheme.isDiscreteValuationRing_stalk (f x.val) hy,
    IsNormalScheme.isDiscreteValuationRing_stalk x.val x.property,
    Flat.stalkMap f x.val,
    inferInstance,
    f.stalkMap_injective_of_isDominant x.val,
    f.map_maximalIdeal_eq_pow_ramificationIdxAt x.val x.property (by rw [hy]; exact one_ne_zero),
    ramificationIdxAt_pos_of_coheight_eq_one f x.property hy⟩

/-- Along a dominant morphism $f : X \to Y$ between locally Noetherian normal integral schemes, at
every $x \in X^{(1)}$ with $f(x) \in Y^{(1)}$, the valuation of a pulled-back rational function
scales by $e_x(f)$: $\mathrm{ord}_x(f^* g) = e_x(f)\,\mathrm{ord}_{f(x)}(g)$. -/
theorem ord_functionFieldMap_of_coheight_eq_one {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsNormalScheme X] [IsNormalScheme Y] (f : X ⟶ Y) [IsDominant f]
    {x : X} (hx : coheight x = 1) (hy : coheight (f x) = 1) (g : Y.functionFieldˣ) :
    X.ord (f.functionFieldMap (g : Y.functionField)) x =
      (f.ramificationIdxAt x : ℤ) * Y.ord (g : Y.functionField) (f x) := by
  have : IsDiscreteValuationRing (X.presheaf.stalk x) :=
    IsNormalScheme.isDiscreteValuationRing_stalk x hx
  have : IsDiscreteValuationRing (Y.presheaf.stalk (f x)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk (f x) hy
  have hpow := f.map_maximalIdeal_eq_pow_ramificationIdxAt x hx (by rw [hy]; exact one_ne_zero)
  obtain ⟨ϖY, hϖY⟩ := IsDiscreteValuationRing.exists_irreducible (Y.presheaf.stalk (f x))
  obtain ⟨ϖX, hϖX⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk x)
  have hmY : maximalIdeal (Y.presheaf.stalk (f x)) = Ideal.span {ϖY} := hϖY.maximalIdeal_eq
  have hmX : maximalIdeal (X.presheaf.stalk x) = Ideal.span {ϖX} := hϖX.maximalIdeal_eq
  have hspan : Ideal.span {(f.stalkMap x).hom ϖY} =
      Ideal.span {ϖX ^ f.ramificationIdxAt x} := by
    rw [← Set.image_singleton, ← Ideal.map_span, ← hmY, hpow, hmX, Ideal.span_singleton_pow]
  have hval_ϖ : IsDiscreteValuationRing.addVal (X.presheaf.stalk x) ((f.stalkMap x).hom ϖY) =
      f.ramificationIdxAt x := by
    rw [(IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr
      (Ideal.span_singleton_eq_span_singleton.mp hspan), hϖX.addVal_pow]
  have hstalk_elem : ∀ (c : Y.presheaf.stalk (f x)), c ≠ 0 →
      X.ord (f.functionFieldMap (algebraMap (Y.presheaf.stalk (f x)) Y.functionField c)) x =
        (f.ramificationIdxAt x : ℤ) *
          Y.ord (algebraMap (Y.presheaf.stalk (f x)) Y.functionField c) (f x) := by
    intro c hc
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖY
    have hmap_ff : f.functionFieldMap (algebraMap (Y.presheaf.stalk (f x)) Y.functionField
        ((u : Y.presheaf.stalk (f x)) * ϖY ^ n)) =
        algebraMap (X.presheaf.stalk x) X.functionField
          ((f.stalkMap x).hom ((u : Y.presheaf.stalk (f x)) * ϖY ^ n)) :=
      f.functionFieldMap_algebraMap_stalk x _
    rw [hmap_ff, ord_stalk_dvr hx, ord_stalk_dvr hy,
      IsDiscreteValuationRing.addVal_def' u hϖY n, ENat.toNat_natCast]
    have hu_val : IsDiscreteValuationRing.addVal (X.presheaf.stalk x)
        ((f.stalkMap x).hom (u : Y.presheaf.stalk (f x))) = 0 :=
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr (u.isUnit.map (f.stalkMap x).hom)
    have hvalX : IsDiscreteValuationRing.addVal (X.presheaf.stalk x)
        ((f.stalkMap x).hom ((u : Y.presheaf.stalk (f x)) * ϖY ^ n)) =
        (f.ramificationIdxAt x * n : ℕ) := by
      rw [map_mul, map_pow, IsDiscreteValuationRing.addVal_mul, hu_val, zero_add,
        IsDiscreteValuationRing.addVal_pow, hval_ϖ, nsmul_eq_mul, mul_comm, Nat.cast_mul]
    rw [hvalX, ENat.toNat_natCast, Nat.cast_mul]
  obtain ⟨a, b, hb, hg_eq⟩ := IsFractionRing.div_surjective (A := Y.presheaf.stalk (f x))
    (g : Y.functionField)
  have ha0 : a ≠ 0 := fun ha ↦ Units.ne_zero g (by rw [← hg_eq, ha, map_zero, zero_div])
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha_ff : algebraMap (Y.presheaf.stalk (f x)) Y.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha0
  have hb_ff : algebraMap (Y.presheaf.stalk (f x)) Y.functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  have hfa_ff : f.functionFieldMap (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) ≠ 0 :=
    (map_ne_zero_iff f.functionFieldMap.hom f.functionFieldMap.hom.injective).mpr ha_ff
  have hfb_ff : f.functionFieldMap (algebraMap (Y.presheaf.stalk (f x)) Y.functionField b) ≠ 0 :=
    (map_ne_zero_iff f.functionFieldMap.hom f.functionFieldMap.hom.injective).mpr hb_ff
  rw [← hg_eq, div_eq_mul_inv, show f.functionFieldMap _ = f.functionFieldMap.hom _ from rfl,
    map_mul, map_inv₀, X.ord_mul hfa_ff (inv_ne_zero hfb_ff), Scheme.ord_inv,
    Y.ord_mul ha_ff (inv_ne_zero hb_ff), Scheme.ord_inv]
  change X.ord (f.functionFieldMap _) x + -X.ord (f.functionFieldMap _) x = _
  rw [hstalk_elem a ha0, hstalk_elem b hb0]
  ring

/-- At any $x \in X^{(1)}$ mapping to the generic point $\eta_Y$ along a dominant morphism
$f : X \to Y$ of locally Noetherian integral schemes, every $g \in K(Y)^\times$ pulls back to a
unit in $\mathcal{O}_{X,x}$ and therefore satisfies $\mathrm{ord}_x(f^* g) = 0$. -/
theorem ord_functionFieldMap_of_eq_genericPoint {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] (f : X ⟶ Y) [IsDominant f]
    {x : X} (hx : coheight x = 1) (hfx : f x = genericPoint Y) (g : Y.functionFieldˣ) :
    X.ord (f.functionFieldMap (g : Y.functionField)) x = 0 := by
  let eStalk : Y.presheaf.stalk (f x) ≃+* Y.functionField :=
    (Y.presheaf.stalkCongr (Inseparable.of_eq hfx)).commRingCatIsoToRingEquiv
  let uY : (Y.presheaf.stalk (f x))ˣ := (Units.mapEquiv eStalk.toMulEquiv).symm g
  have huY : algebraMap (Y.presheaf.stalk (f x)) Y.functionField (uY : Y.presheaf.stalk (f x)) =
      (g : Y.functionField) :=
    congrArg Units.val ((Units.mapEquiv eStalk.toMulEquiv).apply_symm_apply g)
  have huX : IsUnit ((f.stalkMap x).hom (uY : Y.presheaf.stalk (f x))) :=
    uY.isUnit.map (f.stalkMap x).hom
  rw [← huY, f.functionFieldMap_algebraMap_stalk x _, Scheme.ord_algebraMap_stalk hx,
    (TauCeti.Ring.ord_eq_zero_iff _).mpr huX, ENat.toNat_zero, Nat.cast_zero]

/-- **Contravariant functoriality $(g \circ f)^* = f^* \circ g^*$ of `ramifiedPullback`** along
composable flat morphisms between Noetherian integral schemes. -/
@[simp, grind =]
theorem ramifiedPullback_comp_of_flat {X Y Z : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    [AlgebraicGeometry.IsNoetherian Z] (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] [Flat g] :
    ramifiedPullback (f ≫ g) = (ramifiedPullback f).comp (ramifiedPullback g) := by
  refine AddMonoidHom.ext fun D ↦ ?_
  ext x
  rw [AddMonoidHom.comp_apply]
  rcases apply_eq_genericPoint_or_coheight_eq_one_of_flat f x with hfx_gen | hfx1
  · have hfg_gen : (f ≫ g) x.val = genericPoint Z := by
      change g (f x.val) = genericPoint Z
      rw [hfx_gen]
      exact g.genericPoint_eq_of_isDominant
    have hfx_ne1 : coheight (f x.val) ≠ 1 := by
      rw [hfx_gen, coheight_eq_zero.mpr Scheme.isMax_genericPoint]
      exact zero_ne_one
    have hfg_ne1 : coheight ((f ≫ g) x.val) ≠ 1 := by
      rw [hfg_gen, coheight_eq_zero.mpr Scheme.isMax_genericPoint]
      exact zero_ne_one
    rw [coeff_ramifiedPullback_of_coheight_ne_one (f ≫ g) D hfg_ne1,
      coeff_ramifiedPullback_of_coheight_ne_one f (ramifiedPullback g D) hfx_ne1]
  · let y : CodimensionOnePoint Y := ⟨f x.val, hfx1⟩
    rw [coeff_ramifiedPullback_of_coheight_eq_one f (ramifiedPullback g D) hfx1]
    rcases apply_eq_genericPoint_or_coheight_eq_one_of_flat g y with hgy_gen | hgy1
    · have hgy_ne1 : coheight (g y.val) ≠ 1 := by
        rw [hgy_gen, coheight_eq_zero.mpr Scheme.isMax_genericPoint]
        exact zero_ne_one
      have hfg_ne1 : coheight ((f ≫ g) x.val) ≠ 1 := hgy_ne1
      rw [coeff_ramifiedPullback_of_coheight_ne_one (f ≫ g) D hfg_ne1,
        coeff_ramifiedPullback_of_coheight_ne_one g D hgy_ne1, mul_zero]
    · have hfg1 : coheight ((f ≫ g) x.val) = 1 := hgy1
      rw [coeff_ramifiedPullback_of_coheight_eq_one (f ≫ g) D hfg1,
        coeff_ramifiedPullback_of_coheight_eq_one g D hgy1,
        f.ramificationIdxAt_comp g x.val, Nat.cast_mul, mul_assoc]
      rfl

section NormalNoetherianFlat

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
  [AlgebraicGeometry.IsNoetherian Z] [IsNormalScheme X] [IsNormalScheme Y] [IsNormalScheme Z]

/-- **Ramified pullback commutes with principal Weil divisors.** Along any flat morphism
$f : X \to Y$ between Noetherian normal integral schemes and for every $g \in K(Y)^\times$
(represented additively), $f^*(\mathrm{div}_Y(g)) = \mathrm{div}_X(f^* g)$. -/
@[simp, grind =]
theorem ramifiedPullback_principalDivisor (f : X ⟶ Y) [Flat f]
    (g : Additive Y.functionFieldˣ) :
    ramifiedPullback f ((WeilDivisor.OrderSystem.ofScheme Y).principalDivisor g) =
      (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
        (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom (Additive.toMul g))) := by
  ext x
  rcases apply_eq_genericPoint_or_coheight_eq_one_of_flat f x with hgen | hy1
  · have hne1 : coheight (f x.val) ≠ 1 := by
      rw [hgen, coheight_eq_zero.mpr Scheme.isMax_genericPoint]
      exact zero_ne_one
    rw [coeff_ramifiedPullback_of_coheight_ne_one f _ hne1,
      WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
      orderAt_apply, toMul_ofMul, Units.coe_map]
    exact (ord_functionFieldMap_of_eq_genericPoint f x.property hgen (Additive.toMul g)).symm
  · rw [coeff_ramifiedPullback_of_coheight_eq_one f _ hy1,
      WeilDivisor.OrderSystem.coeff_principalDivisor,
      WeilDivisor.OrderSystem.coeff_principalDivisor,
      WeilDivisor.OrderSystem.ofScheme_ord, WeilDivisor.OrderSystem.ofScheme_ord,
      orderAt_apply, orderAt_apply, toMul_ofMul, Units.coe_map]
    exact (ord_functionFieldMap_of_coheight_eq_one f x.property hy1 (Additive.toMul g)).symm

/-- Multiplicative-unit spelling of `ramifiedPullback_principalDivisor` for $g \in K(Y)^\times$. -/
theorem ramifiedPullback_principalDivisor_ofMul (f : X ⟶ Y) [Flat f] (g : Y.functionFieldˣ) :
    ramifiedPullback f
        ((WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul g)) =
      (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
        (Additive.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom g)) :=
  ramifiedPullback_principalDivisor f (Additive.ofMul g)

/-- **Flat pullback on Weil divisor class groups** $f^* : \mathrm{Cl}(Y) \to \mathrm{Cl}(X)$
induced by a flat morphism $f : X \to Y$ between Noetherian normal integral schemes. -/
def flatClassGroupPullback (f : X ⟶ Y) [Flat f] :
    (WeilDivisor.OrderSystem.ofScheme Y).ClassGroup →+
      (WeilDivisor.OrderSystem.ofScheme X).ClassGroup :=
  WeilDivisor.OrderSystem.ClassGroup.lift (WeilDivisor.OrderSystem.ofScheme Y)
    ((WeilDivisor.OrderSystem.ofScheme X).divisorClass.comp (ramifiedPullback f))
    fun g ↦ by
      simp only [AddMonoidHom.comp_apply, ramifiedPullback_principalDivisor,
        WeilDivisor.OrderSystem.divisorClass_principalDivisor]

/-- Definitional unfolding of `SchemeWeilDivisor.flatClassGroupPullback`. -/
theorem flatClassGroupPullback_def (f : X ⟶ Y) [Flat f] :
    flatClassGroupPullback f =
      WeilDivisor.OrderSystem.ClassGroup.lift (WeilDivisor.OrderSystem.ofScheme Y)
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass.comp (ramifiedPullback f))
        (fun g ↦ by
          simp only [AddMonoidHom.comp_apply, ramifiedPullback_principalDivisor,
            WeilDivisor.OrderSystem.divisorClass_principalDivisor]) := rfl

/-- Evaluation of `flatClassGroupPullback f` on the divisor class of a Weil divisor `D`. -/
@[simp, grind =]
theorem flatClassGroupPullback_divisorClass (f : X ⟶ Y) [Flat f] (D : SchemeWeilDivisor Y) :
    flatClassGroupPullback f ((WeilDivisor.OrderSystem.ofScheme Y).divisorClass D) =
      (WeilDivisor.OrderSystem.ofScheme X).divisorClass (ramifiedPullback f D) :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass _ _ _ D

/-- Identity functoriality of `flatClassGroupPullback`. -/
@[simp, grind =]
theorem flatClassGroupPullback_id :
    flatClassGroupPullback (𝟙 X) =
      AddMonoidHom.id (WeilDivisor.OrderSystem.ofScheme X).ClassGroup := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
  simp

/-- Composition functoriality $(g \circ f)^* = f^* \circ g^*$ of `flatClassGroupPullback`. -/
@[simp, grind =]
theorem flatClassGroupPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] [Flat g] :
    flatClassGroupPullback (f ≫ g) =
      (flatClassGroupPullback f).comp (flatClassGroupPullback g) := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme Z).divisorClass_surjective c
  simp

/-- Along the open immersion $U.\iota : U \hookrightarrow X$ of a nonempty open subscheme of a
Noetherian normal integral scheme, `flatClassGroupPullback U.ι` coincides with
`restrictClassGroup U`. -/
theorem flatClassGroupPullback_opens_ι (U : X.Opens) [Nonempty U] :
    flatClassGroupPullback U.ι = restrictClassGroup U := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
  rw [flatClassGroupPullback_divisorClass, restrictClassGroup_divisorClass,
    ramifiedPullback_opens_ι]

/-- **Cartier pullback comparison:** for any flat morphism $f : X \to Y$ between Noetherian normal
integral schemes and every Cartier divisor $D \in \mathrm{CaDiv}(Y)$,
$\mathrm{cyc}_X(f^*_{\mathrm{Ca}} D) = f^*(\mathrm{cyc}_Y(D))$. -/
theorem toWeilDivisor_pullback_eq_ramifiedPullback (f : X ⟶ Y) [Flat f]
    (D : Scheme.CartierDivisor Y) :
    Scheme.CartierDivisor.toWeilDivisorHom (Scheme.CartierDivisor.pullback f D) =
      ramifiedPullback f (Scheme.CartierDivisor.toWeilDivisorHom D) := by
  ext x
  obtain ⟨U, -, hxU, g₀, hg₀⟩ := D.exists_localEquation_le ⊤ (Opens.mem_top (f x.val))
  let _ : Nonempty U := ⟨⟨f x.val, hxU⟩⟩
  let _ : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x.val, hxU⟩⟩
  let g : Additive Y.functionFieldˣ := Additive.ofMul g₀
  have hDg : D |_ U = Scheme.rationalUnitClass Y U g := hg₀.symm
  have hpull := Scheme.CartierDivisor.pullback_restrict_of_restrict_eq_rationalUnitClass
    f D U g hDg
  rw [Scheme.CartierDivisor.toWeilDivisorHom_apply, Scheme.CartierDivisor.coeff_toWeilDivisor,
    Scheme.CartierDivisor.orderAt_eq_of_restrict_eq_rationalUnitClass _ x (f ⁻¹ᵁ U) hxU _ hpull,
    orderAt_apply, toMul_ofMul, Units.coe_map]
  rcases apply_eq_genericPoint_or_coheight_eq_one_of_flat f x with hgen | hy1
  · have hne1 : coheight (f x.val) ≠ 1 := by
      rw [hgen, coheight_eq_zero.mpr Scheme.isMax_genericPoint]
      exact zero_ne_one
    rw [coeff_ramifiedPullback_of_coheight_ne_one f _ hne1]
    exact ord_functionFieldMap_of_eq_genericPoint f x.property hgen (Additive.toMul g)
  · rw [coeff_ramifiedPullback_of_coheight_eq_one f _ hy1,
      Scheme.CartierDivisor.toWeilDivisorHom_apply, Scheme.CartierDivisor.coeff_toWeilDivisor,
      Scheme.CartierDivisor.orderAt_eq_of_restrict_eq_rationalUnitClass D ⟨f x.val, hy1⟩ U hxU g
          hDg,
      orderAt_apply]
    exact ord_functionFieldMap_of_coheight_eq_one f x.property hy1 (Additive.toMul g)

end NormalNoetherianFlat

end FlatPullbackDescent

end SchemeWeilDivisor

end

end TauCeti.AlgebraicGeometry

