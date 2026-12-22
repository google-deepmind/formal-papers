module

public import PaperLib.NumericalAnalysis.ScatteredData.LocalReproduction

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Multi-Index Convex Taylor Remainder and Native-Space Power-Function Bounds

Multivariate Taylor remainders within convex Euclidean domains and Wendland–Fasshauer fill-distance
error bounds for reproducing-kernel power functions and native-space interpolants:

1. **Multi-index derivatives within convex domains (`RadialBasis`)**: `RadialBasis.MultiIndex`,
   canonical coordinate words `RadialBasis.multiIndexWord`, word multiplicity counting
   `RadialBasis.wordMultiIndex` up to permutation, within-domain partial derivatives
   `RadialBasis.multiDerivWithin`, and the local second-argument derivative maximum
   `RadialBasis.secondArgDerivMax` with nonnegativity, monotonicity, joint continuity, and
   automatic boundedness on compact convex domains.
2. **Convex-domain Taylor formula with integral remainder (`RadialBasis`)**: permutation symmetry
   of `iteratedFDerivWithin` on convex sets with nonempty interior, word-order invariance,
   within-domain Taylor polynomials `RadialBasis.taylorPolyWithin` in
   `RadialBasis.euclideanPolySubspace`, the integral remainder identity, and the $d^{m/2} / m!$
   multi-index remainder bound.
3. **Power-function and native-space fill-distance error bounds (`RKHS`, `Matrix`)**: kernel-uniform
   open-ball and closed-ball $O(h_{X, \Psi}^{m / 2})$ bounds on `RKHS.powerFunction`, even-order
   $C^{2\gamma}$ $O(h_{X, \Psi}^\gamma)$ bounds on `RKHS.powerFunction` and native-space
   interpolation error $|f(y) - s(y)|$, and a Gaussian hypercube non-vacuity witness on $[0, 1]^d$.

## Main declarations

* `RadialBasis.MultiIndex`, `RadialBasis.instFintypeMultiIndex`,
  `RadialBasis.instNonemptyMultiIndex`, `RadialBasis.multiIndexWord`,
  `RadialBasis.card_filter_multiIndexWord_eq`, `RadialBasis.wordMultiIndex`,
  `RadialBasis.wordMultiIndex_multiIndexWord`, `RadialBasis.exists_perm_word_eq_multiIndexWord_comp`
* `RadialBasis.multiDerivWithin`, `RadialBasis.multiDerivWithin_eq_iteratedFDeriv`,
  `RadialBasis.multiDerivWithin_eq_coordinateDeriv`, `RadialBasis.secondArgDerivMax`,
  `RadialBasis.secondArgDerivMax_nonneg`, `RadialBasis.abs_multiDerivWithin_le_secondArgDerivMax`,
  `RadialBasis.secondArgDerivMax_mono`, `RadialBasis.continuousOn_multiDerivWithin_secondArg`,
  `RadialBasis.bddAbove_multiDerivWithin_secondArg_of_subset`
* `RadialBasis.iteratedFDerivWithin_perm_eq`,
  `RadialBasis.iteratedFDerivWithin_single_eq_multiDerivWithin`, `RadialBasis.taylorPolyWithin`,
  `RadialBasis.taylorPolyWithin_self`, `RadialBasis.taylorPolyWithin_mem_euclideanPolySubspace`,
  `RadialBasis.sub_taylorPolyWithin_eq_integral`, `RadialBasis.abs_sub_taylorPolyWithin_le`
* `RKHS.exists_powerFunction_le_fillDistance_rpow_uniform`,
  `RKHS.exists_powerFunction_le_fillDistance_rpow`,
  `RKHS.exists_powerFunction_le_fillDistance_rpow_closedBall`,
  `RKHS.exists_abs_sub_le_fillDistance_rpow`, `RKHS.exists_powerFunction_le_fillDistance_pow`,
  `RKHS.exists_abs_sub_le_fillDistance_pow`, `Matrix.IsStrictlyCPD.posSemidef`,
  `RadialBasis.posSemidef_gaussianKernel`, `RadialBasis.contDiff_uncurry_gaussianKernel`,
  `RKHS.exists_powerFunction_le_fillDistance_pow_gaussian_Icc_pi`

## References

* Fabiana Camattari, Sabrina Guastavino, Francesco Marchetti, Emma Perracchione, *Feature
  Understanding and Sparsity Enhancement via 2-Layered kernel machines (2L-FUSE)*,
  arXiv:2509.07806 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Function Filter MeasureTheory
open scoped InnerProductSpace Topology ContDiff

private lemma add_smul_sub_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {y w : E} (hy : y ∈ S) (hw : w ∈ S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : y + t • (w - y) ∈ S := by
  have hcomb : (1 - t) • y + t • w = y + t • (w - y) := by rw [sub_smul, one_smul, smul_sub]; abel
  rw [← hcomb]; exact hS hy hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-! ### 1. Multi-Index Partial Derivatives Within Convex Domains and Second-Argument Seminorm -/

namespace RadialBasis

/-- Homogeneous multi-indices `β : Fin d → ℕ` of exact total order `∑ i, β i = m`. -/
abbrev MultiIndex (d m : ℕ) : Type := {β : Fin d → ℕ // ∑ i : Fin d, β i = m}

/-- Computable `Fintype` structure on `RadialBasis.MultiIndex d m` via subtype embedding into
`MvPolynomial.PrincipalLattice d m`. -/
instance instFintypeMultiIndex (d m : ℕ) : Fintype (MultiIndex d m) :=
  Fintype.ofEquiv {α : MvPolynomial.PrincipalLattice d m // ∑ i : Fin d, α.val i = m}
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩, invFun :=
        fun β ↦ ⟨⟨β.val, β.property.le⟩, β.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- For `d ≥ 1`, `RadialBasis.MultiIndex d m` is inhabited by concentrating weight `m` on `0`. -/
instance instNonemptyMultiIndex (d m : ℕ) [NeZero d] : Nonempty (MultiIndex d m) :=
  ⟨⟨Pi.single 0 m, by simp⟩⟩

private lemma length_flatMap_replicate {d : ℕ} (α : Fin d → ℕ) :
    ((List.finRange d).flatMap fun i ↦ List.replicate (α i) i).length = ∑ i : Fin d, α i := by
  rw [List.length_flatMap]
  have hmap : List.map (fun i : Fin d ↦ (List.replicate (α i) i).length) (List.finRange d) =
      List.ofFn α := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [hmap, List.sum_ofFn]

private lemma count_replicate_fin {d : ℕ} (a b : Fin d) (k : ℕ) :
    (List.replicate k a).count b = if a = b then k else 0 := by
  by_cases h : a = b
  · subst h; simp
  · simp [List.count_replicate, h]

private lemma count_flatMap_replicate {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    ((List.finRange d).flatMap fun j ↦ List.replicate (α j) j).count i = α i := by
  rw [List.count_flatMap, Function.comp_def]
  have hmap : List.map (fun j : Fin d ↦ (List.replicate (α j) j).count i) (List.finRange d) =
      List.ofFn (fun j : Fin d ↦ if j = i then α j else 0) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp [count_replicate_fin]
  rw [hmap, List.sum_ofFn]; simp

/-- Canonical nondecreasing coordinate word `Fin m → Fin d` realizing `β : MultiIndex d m` by
repeating each coordinate `i : Fin d` exactly `β.1 i` times. -/
def multiIndexWord {d m : ℕ} (β : MultiIndex d m) (r : Fin m) : Fin d :=
  ((List.finRange d).flatMap fun i ↦ List.replicate (β.val i) i)[r.val]'(by
    rw [length_flatMap_replicate, β.property]; exact r.isLt)

/-- Definitional unfolding of `RadialBasis.multiIndexWord`. -/
theorem multiIndexWord_def {d m : ℕ} (β : MultiIndex d m) (r : Fin m) :
    multiIndexWord β r = ((List.finRange d).flatMap fun i ↦ List.replicate (β.val i) i)[r.val]'(by
      rw [length_flatMap_replicate, β.property]; exact r.isLt) := by rfl

private lemma ofFn_multiIndexWord {d m : ℕ} (β : MultiIndex d m) :
    List.ofFn (multiIndexWord β) = (List.finRange d).flatMap fun i ↦ List.replicate (β.val i) i :=
  List.ext_getElem (by rw [List.length_ofFn, length_flatMap_replicate, β.property])
    fun _ _ _ ↦ by simp [multiIndexWord]

/-- Each coordinate `i : Fin d` occurs in `multiIndexWord β` with multiplicity `β.1 i`. -/
@[simp]
theorem card_filter_multiIndexWord_eq {d m : ℕ} (β : MultiIndex d m) (i : Fin d) :
    (Finset.univ.filter fun r : Fin m ↦ multiIndexWord β r = i).card = β.val i := by
  have hcnt := count_flatMap_replicate β.val i
  rw [← ofFn_multiIndexWord, List.count_ofFn] at hcnt
  simpa [beq_iff_eq] using hcnt

/-- Multi-index `wordMultiIndex w : MultiIndex d m` counting coordinate multiplicities in `w`. -/
def wordMultiIndex {d m : ℕ} (w : Fin m → Fin d) : MultiIndex d m :=
  ⟨fun i ↦ (Finset.univ.filter fun r : Fin m ↦ w r = i).card, by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := w) (s := Finset.univ) (t := Finset.univ) (fun r _ ↦ Finset.mem_univ (w r))
    simpa using h.symm⟩

/-- Definitional unfolding of `RadialBasis.wordMultiIndex`. -/
theorem wordMultiIndex_def {d m : ℕ} (w : Fin m → Fin d) :
    (wordMultiIndex w).val = fun i ↦ (Finset.univ.filter fun r : Fin m ↦ w r = i).card := by rfl

@[simp, grind =]
theorem wordMultiIndex_apply {d m : ℕ} (w : Fin m → Fin d) (i : Fin d) :
    (wordMultiIndex w).val i = (Finset.univ.filter fun r : Fin m ↦ w r = i).card := by rfl

/-- `wordMultiIndex` is a left inverse to `multiIndexWord`. -/
@[simp, grind =]
theorem wordMultiIndex_multiIndexWord {d m : ℕ} (β : MultiIndex d m) :
    wordMultiIndex (multiIndexWord β) = β :=
  Subtype.ext (funext (card_filter_multiIndexWord_eq β))

/-- Every coordinate word `w : Fin m → Fin d` is obtained from the canonical word
`multiIndexWord (wordMultiIndex w)` by permuting `Fin m`. -/
theorem exists_perm_word_eq_multiIndexWord_comp {d m : ℕ} (w : Fin m → Fin d) :
    ∃ σ : Equiv.Perm (Fin m), w = multiIndexWord (wordMultiIndex w) ∘ σ := by
  let u := multiIndexWord (wordMultiIndex w)
  have hcard : ∀ i : Fin d,
      Fintype.card {r : Fin m // w r = i} = Fintype.card {r : Fin m // u r = i} := fun i ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (card_filter_multiIndexWord_eq (wordMultiIndex w) i).symm
  let e : ∀ i : Fin d, {r : Fin m // w r = i} ≃ {r : Fin m // u r = i} :=
    fun i ↦ Fintype.equivOfCardEq (hcard i)
  refine ⟨(Equiv.sigmaFiberEquiv w).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u)), funext fun r ↦ ?_⟩
  exact ((e (w r) ⟨r, rfl⟩).property).symm

/-- Order-`m` partial derivative $D_\Psi^\beta g(x)$ of `g` within `Ψ` for `β : MultiIndex d m`. -/
noncomputable def multiDerivWithin {d m : ℕ} (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    (β : MultiIndex d m) (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedFDerivWithin ℝ m g Ψ x (fun r ↦ EuclideanSpace.single (multiIndexWord β r) 1)

/-- Definitional unfolding of `RadialBasis.multiDerivWithin`. -/
theorem multiDerivWithin_def {d m : ℕ} (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    (β : MultiIndex d m) (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multiDerivWithin Ψ β g x =
      iteratedFDerivWithin ℝ m g Ψ x (fun r ↦ EuclideanSpace.single (multiIndexWord β r) 1) := by
  rfl

/-- Compatibility of `multiDerivWithin` with global `iteratedFDeriv` on `UniqueDiffOn` sets. -/
theorem multiDerivWithin_eq_iteratedFDeriv {d m : ℕ} {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hΨ : UniqueDiffOn ℝ Ψ) (β : MultiIndex d m) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ m g) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ψ) :
    multiDerivWithin Ψ β g x =
      iteratedFDeriv ℝ m g x (fun r ↦ EuclideanSpace.single (multiIndexWord β r) 1) := by
  rw [multiDerivWithin_def, iteratedFDerivWithin_eq_iteratedFDeriv hΨ hg.contDiffAt hx]

/-- Compatibility of `multiDerivWithin` with `TauCeti.coordinateDeriv` on `UniqueDiffOn` sets. -/
theorem multiDerivWithin_eq_coordinateDeriv {d m : ℕ} {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hΨ : UniqueDiffOn ℝ Ψ) (β : MultiIndex d m) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ m g) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ψ) :
    multiDerivWithin Ψ β g x = TauCeti.coordinateDeriv (List.ofFn (multiIndexWord β)) g x := by
  rw [multiDerivWithin_eq_iteratedFDeriv hΨ β hg hx]
  exact Shepard.iteratedFDeriv_single_eq_coordinateDeriv (multiIndexWord β) isOpen_univ
    hg.contDiffOn (Set.mem_univ x)

/-- Local second-argument order-`m` derivative maximum
$\max_{|\beta| = m} \sup_{(v, w) \in S \times S} |D_{\Psi, 2}^\beta \kappa(v, w)|$ of `κ` on `S`. -/
noncomputable def secondArgDerivMax {d : ℕ} (m : ℕ) (Ψ S : Set (EuclideanSpace ℝ (Fin d)))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup (Set.range fun β : MultiIndex d m ↦
    sSup ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |multiDerivWithin Ψ β (κ p.1) p.2|) '' (S ×ˢ S)))

/-- Definitional unfolding of `RadialBasis.secondArgDerivMax`. -/
theorem secondArgDerivMax_def {d : ℕ} (m : ℕ) (Ψ S : Set (EuclideanSpace ℝ (Fin d)))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    secondArgDerivMax m Ψ S κ = sSup (Set.range fun β : MultiIndex d m ↦
      sSup ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |multiDerivWithin Ψ β (κ p.1) p.2|) '' (S ×ˢ S))) := by rfl

/-- `secondArgDerivMax m Ψ S κ` is always nonnegative. -/
theorem secondArgDerivMax_nonneg {d : ℕ} (m : ℕ) (Ψ S : Set (EuclideanSpace ℝ (Fin d)))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ secondArgDerivMax m Ψ S κ := by
  rw [secondArgDerivMax_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨_, rfl⟩
  refine Real.sSup_nonneg ?_; rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _

/-- Pointwise bound by `secondArgDerivMax` when bounded above on `S ×ˢ S`. -/
theorem abs_multiDerivWithin_le_secondArgDerivMax {d m : ℕ}
    {Ψ S : Set (EuclideanSpace ℝ (Fin d))}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : ∀ β : MultiIndex d m,
      BddAbove ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |multiDerivWithin Ψ β (κ p.1) p.2|) '' (S ×ˢ S)))
    (β : MultiIndex d m) {v w : EuclideanSpace ℝ (Fin d)} (hv : v ∈ S) (hw : w ∈ S) :
    |multiDerivWithin Ψ β (κ v) w| ≤ secondArgDerivMax m Ψ S κ := by
  rw [secondArgDerivMax_def]
  exact (le_csSup (hbdd β) ⟨(v, w), ⟨hv, hw⟩, rfl⟩).trans
    (le_csSup (Set.finite_range _).bddAbove ⟨β, rfl⟩)

/-- Monotonicity of `secondArgDerivMax` in `S₁ ⊆ S₂` when bounded above on `S₂ ×ˢ S₂`. -/
theorem secondArgDerivMax_mono {d m : ℕ} {Ψ S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S₁ ⊆ S₂) {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : ∀ β : MultiIndex d m,
      BddAbove ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |multiDerivWithin Ψ β (κ p.1) p.2|) '' (S₂ ×ˢ S₂))) :
    secondArgDerivMax m Ψ S₁ κ ≤ secondArgDerivMax m Ψ S₂ κ := by
  by_cases hne_idx : Nonempty (MultiIndex d m)
  · rw [secondArgDerivMax_def]
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨β, rfl⟩
    rcases S₁.eq_empty_or_nonempty with rfl | hS₁
    · simp [secondArgDerivMax_nonneg]
    · refine csSup_le ((hS₁.prod hS₁).image _) ?_
      rintro _ ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
      exact abs_multiDerivWithin_le_secondArgDerivMax hbdd β (hS hv) (hS hw)
  · have : IsEmpty (MultiIndex d m) := not_nonempty_iff.mp hne_idx
    simp [secondArgDerivMax_def, Set.range_eq_empty]

/-- Joint continuity on `Ψ ×ˢ Ψ` of `(v, w) ↦ multiDerivWithin Ψ β (κ v) w` when
`ContDiffOn ℝ m (Function.uncurry κ) (Ψ ×ˢ Ψ)` on convex `Ψ` with nonempty interior. -/
theorem continuousOn_multiDerivWithin_secondArg {d m : ℕ} {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty) (β : MultiIndex d m)
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ : ContDiffOn ℝ m (Function.uncurry κ) (Ψ ×ˢ Ψ)) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      multiDerivWithin Ψ β (κ p.1) p.2) (Ψ ×ˢ Ψ) :=
  (hκ.continuousOn_iteratedFDerivWithin_prod_right
    ((uniqueDiffOn_convex hconv hint).prod (uniqueDiffOn_convex hconv hint)) m le_rfl).eval_const
    (fun r ↦ EuclideanSpace.single (multiIndexWord β r) 1)

/-- Automatic upper boundedness on `S ×ˢ S` (`S ⊆ Ψ`) of `|multiDerivWithin Ψ β (κ p.1) p.2|`
when `Ψ` is compact, convex, has nonempty interior, and `Function.uncurry κ` is $C^m$ on
`Ψ ×ˢ Ψ`. -/
theorem bddAbove_multiDerivWithin_secondArg_of_subset {d m : ℕ}
    {Ψ S : Set (EuclideanSpace ℝ (Fin d))} (hcomp : IsCompact Ψ) (hconv : Convex ℝ Ψ)
    (hint : (interior Ψ).Nonempty) (hS : S ⊆ Ψ) (β : MultiIndex d m)
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ : ContDiffOn ℝ m (Function.uncurry κ) (Ψ ×ˢ Ψ)) :
    BddAbove ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |multiDerivWithin Ψ β (κ p.1) p.2|) '' (S ×ˢ S)) := by
  have hcont := continuous_abs.comp_continuousOn
    (continuousOn_multiDerivWithin_secondArg hconv hint β hκ)
  exact ((hcomp.prod hcomp).image_of_continuousOn hcont).bddAbove.mono
    (Set.image_mono (Set.prod_mono hS hS))

/-! ### 2. Convex-Domain Schwarz Symmetry and Taylor Formula with Integral Remainder -/

private lemma iteratedFDeriv_perm_eq_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {k : ℕ} {z : E}
    (hg : ContDiffAt ℝ k g z) (σ : Equiv.Perm (Fin k)) (v : Fin k → E) :
    iteratedFDeriv ℝ k g z (v ∘ σ) = iteratedFDeriv ℝ k g z v := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hg.contDiffOn (m := k) le_rfl (by simp)
  obtain ⟨V, hVU, hVopen, hzV⟩ := mem_nhds_iff.mp hU_mem
  have hV : ContDiffOn ℝ k g V := hU_cd.mono hVU
  have hAlong : ∀ (j : ℕ), (j : WithTop ℕ∞) ≤ k → ∀ (m : Fin j → E) {x : E}, x ∈ V →
      TauCeti.iteratedFDerivAlong ℝ (List.ofFn m) g x = iteratedFDeriv ℝ j g x m := fun j ↦ by
    induction j with
    | zero => intro _ m _ _; simp [Subsingleton.elim m Fin.elim0]
    | succ j ih =>
      intro hj m x hx
      have hlt : (j : WithTop ℕ∞) < k := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hj
      have hev : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i : Fin j ↦ m i.succ) g =ᶠ[𝓝 x]
          fun y ↦ iteratedFDeriv ℝ j g y (fun i : Fin j ↦ m i.succ) :=
        Filter.eventually_of_mem (hVopen.mem_nhds hx) fun y hy ↦ ih hlt.le _ hy
      rw [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq,
        fderiv_continuousMultilinear_apply_const_apply
          ((hV.contDiffAt (hVopen.mem_nhds hx)).differentiableAt_iteratedFDeriv hlt),
        iteratedFDeriv_succ_apply_left]; rfl
  have hSwap : ∀ (u w : E) (vs : List E), ((u :: w :: vs).length : WithTop ℕ∞) ≤ k →
      ∀ {x : E}, x ∈ V → TauCeti.iteratedFDerivAlong ℝ (u :: w :: vs) g x =
        TauCeti.iteratedFDerivAlong ℝ (w :: u :: vs) g x := fun u w vs hlen x hx ↦ by
    have h2 : ContDiffAt ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs g) x :=
      (hV.iteratedFDerivAlong hVopen vs
        (le_of_eq_of_le (by simp only [List.length_cons]; push_cast; ring) hlen)).contDiffAt
        (hVopen.mem_nhds hx)
    have hd : DifferentiableAt ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs g)) x :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons,
      fderiv_clm_apply hd (differentiableAt_const w), TauCeti.iteratedFDerivAlong_cons_apply,
      TauCeti.iteratedFDerivAlong_cons, fderiv_clm_apply hd (differentiableAt_const u),
      fderiv_const_apply w, fderiv_const_apply u]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    exact h2.isSymmSndFDerivAt (by simp) u w
  have hPerm : ∀ {vs ws : List E}, vs.Perm ws → (vs.length : WithTop ℕ∞) ≤ k → ∀ {x : E}, x ∈ V →
      TauCeti.iteratedFDerivAlong ℝ vs g x = TauCeti.iteratedFDerivAlong ℝ ws g x := by
    intro vs ws h; induction h with
    | nil => intro _ _ _; rfl
    | @cons a l₁ l₂ _ ih =>
      intro hlen x hx
      have hev : TauCeti.iteratedFDerivAlong ℝ l₁ g =ᶠ[𝓝 x] TauCeti.iteratedFDerivAlong ℝ l₂ g :=
        Filter.eventually_of_mem (hVopen.mem_nhds hx) fun y hy ↦
          ih (le_trans (by exact_mod_cast Nat.le_succ _) hlen) hy
      rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
        hev.fderiv_eq]
    | swap a b l => intro hlen x hx; exact hSwap b a l hlen hx
    | trans h₁₂ _ ih₁ ih₂ =>
      intro hlen x hx; exact (ih₁ hlen hx).trans (ih₂ (h₁₂.length_eq ▸ hlen) hx)
  rw [← hAlong k le_rfl (v ∘ σ) hzV, ← hAlong k le_rfl v hzV]
  exact hPerm (σ.ofFn_comp_perm v) (by simp) hzV

/-- **Permutation symmetry of `iteratedFDerivWithin` on convex domains**: if `Ψ` is convex with
nonempty interior and `g` is $C^m$ within `Ψ`, then for every `k ≤ m`, `x ∈ Ψ`, `v : Fin k → E`,
and `σ : Equiv.Perm (Fin k)`, `iteratedFDerivWithin ℝ k g Ψ x (v ∘ σ)` equals
`iteratedFDerivWithin ℝ k g Ψ x v`. -/
theorem iteratedFDerivWithin_perm_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : Set E} (hconv : Convex ℝ Ψ)
    (hint : (interior Ψ).Nonempty) {m : WithTop ℕ∞} {g : E → F} (hg : ContDiffOn ℝ m g Ψ)
    {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ m) {x : E} (hx : x ∈ Ψ) (v : Fin k → E)
    (σ : Equiv.Perm (Fin k)) :
    iteratedFDerivWithin ℝ k g Ψ x (v ∘ σ) = iteratedFDerivWithin ℝ k g Ψ x v := by
  have hU : UniqueDiffOn ℝ Ψ := uniqueDiffOn_convex hconv hint
  have hsub : Ψ ⊆ closure (interior Ψ) :=
    subset_closure.trans_eq (hconv.closure_interior_eq_closure_of_nonempty_interior hint).symm
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ k g Ψ) Ψ :=
    hg.continuousOn_iteratedFDerivWithin hk hU
  let f₁ : E → F := fun u ↦ iteratedFDerivWithin ℝ k g Ψ u (v ∘ σ)
  let f₂ : E → F := fun u ↦ iteratedFDerivWithin ℝ k g Ψ u v
  have heq : Set.EqOn f₁ f₂ (interior Ψ) := fun u hu ↦ by
    have hg_at : ContDiffAt ℝ k g u :=
      (hg.of_le hk).contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hu) interior_subset)
    have hfw := iteratedFDerivWithin_eq_iteratedFDeriv hU hg_at (interior_subset hu)
    dsimp only [f₁, f₂]; rw [hfw]; exact iteratedFDeriv_perm_eq_of_contDiffAt hg_at σ v
  have _ : (𝓝[interior Ψ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hsub hx)
  exact tendsto_nhds_unique ((hcont.eval_const (v ∘ σ) x hx).mono interior_subset)
    (((hcont.eval_const v x hx).mono interior_subset).congr'
      (eventually_nhdsWithin_of_forall fun _ hu ↦ (heq hu).symm))

/-- Word-order invariance of within-domain partial derivatives on convex domains with nonempty
interior. -/
theorem iteratedFDerivWithin_single_eq_multiDerivWithin {d m : ℕ}
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ m g Ψ) (w : Fin m → Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ψ) :
    iteratedFDerivWithin ℝ m g Ψ x (fun r ↦ EuclideanSpace.single (w r) 1) =
      multiDerivWithin Ψ (wordMultiIndex w) g x := by
  obtain ⟨σ, hσ⟩ := exists_perm_word_eq_multiIndexWord_comp w
  have hw_eq : (fun r ↦ EuclideanSpace.single (𝕜 := ℝ) (w r) (1 : ℝ)) =
      (fun r ↦ EuclideanSpace.single (𝕜 := ℝ)
        (multiIndexWord (wordMultiIndex w) r) (1 : ℝ)) ∘ σ := by
    conv_lhs => rw [hσ]
    rfl
  rw [hw_eq, multiDerivWithin_def]
  exact iteratedFDerivWithin_perm_eq hconv hint hg le_rfl hx _ σ

/-- Order-`n` multivariate Taylor polynomial of `g` within `Ψ` centered at `y`:
$T_n^\Psi[g; y](w) = \sum_{k=0}^n \frac{1}{k!} D_\Psi^k g(y)(w - y, \dots, w - y)$. -/
noncomputable def taylorPolyWithin {d : ℕ} (n : ℕ) (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (k.factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ k g Ψ y (fun _ ↦ w - y)

/-- Definitional unfolding of `RadialBasis.taylorPolyWithin`. -/
theorem taylorPolyWithin_def {d : ℕ} (n : ℕ) (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    taylorPolyWithin n Ψ y g w = ∑ k ∈ Finset.range (n + 1),
      (k.factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ k g Ψ y (fun _ ↦ w - y) := by rfl

/-- At the expansion center `y`, `taylorPolyWithin n Ψ y g y = g y`. -/
@[simp, grind =]
theorem taylorPolyWithin_self {d : ℕ} (n : ℕ) (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    taylorPolyWithin n Ψ y g y = g y := by
  rw [taylorPolyWithin_def, Finset.sum_range_succ']
  have hzero : ∀ k ∈ Finset.range n,
      ((k + 1).factorial : ℝ)⁻¹ *
        iteratedFDerivWithin ℝ (k + 1) g Ψ y (fun _ ↦ y - y) = 0 := fun k _ ↦ by
    rw [sub_self, (iteratedFDerivWithin ℝ (k + 1) g Ψ y).map_coord_zero (0 : Fin (k + 1)) rfl,
      mul_zero]
  rw [Finset.sum_eq_zero hzero, zero_add]; simp

private lemma continuousMultilinearMap_apply_const_eq_sum_single {d k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    L (fun _ ↦ z) = ∑ w : Fin k → Fin d, (∏ r : Fin k, z (w r)) *
      L (fun r ↦ EuclideanSpace.single (w r) 1) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hz : (fun _ : Fin k ↦ z) =
      fun _ ↦ ∑ j : Fin d, z j • EuclideanSpace.single j (1 : ℝ) := by
    ext r j; simpa [b] using congrFun (congrArg WithLp.ofLp ((b.sum_repr z).symm)) j
  conv_lhs => rw [hz, L.map_sum]
  simp only [L.map_smul_univ, smul_eq_mul]

private lemma prod_coord_eq_euclideanMonomial {d k : ℕ} (w : Fin k → Fin d) :
    (fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ r : Fin k, z (w r)) =
      euclideanMonomial d (∑ r : Fin k, Pi.single (w r) 1) := by
  ext z; induction k with
  | zero => simp
  | succ _ ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun r ↦ w r.succ),
      euclideanMonomial_add_index, euclideanMonomial_single_one]

/-- As a function of `w`, `taylorPolyWithin n Ψ y g` belongs to `euclideanPolySubspace d n`. -/
theorem taylorPolyWithin_mem_euclideanPolySubspace {d : ℕ} (n : ℕ)
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    taylorPolyWithin n Ψ y g ∈ euclideanPolySubspace d n := by
  have hfun : taylorPolyWithin n Ψ y g = ∑ k ∈ Finset.range (n + 1),
      (k.factorial : ℝ)⁻¹ • (fun w ↦ iteratedFDerivWithin ℝ k g Ψ y (fun _ ↦ w - y)) := by
    ext w; simp [taylorPolyWithin_def]
  rw [hfun]
  refine (euclideanPolySubspace d n).sum_mem fun k hk ↦
    (euclideanPolySubspace d n).smul_mem _ ?_
  have hdiag : (fun z : EuclideanSpace ℝ (Fin d) ↦
      iteratedFDerivWithin ℝ k g Ψ y (fun _ ↦ z)) ∈ euclideanPolySubspace d k := by
    have hexp : (fun z : EuclideanSpace ℝ (Fin d) ↦
        iteratedFDerivWithin ℝ k g Ψ y (fun _ ↦ z)) = ∑ w : Fin k → Fin d,
          (iteratedFDerivWithin ℝ k g Ψ y fun r ↦ EuclideanSpace.single (w r) 1) •
            (fun z ↦ ∏ r : Fin k, z (w r)) := by
      ext z; rw [continuousMultilinearMap_apply_const_eq_sum_single]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hexp]
    refine (euclideanPolySubspace d k).sum_mem fun w _ ↦
      (euclideanPolySubspace d k).smul_mem _ ?_
    rw [prod_coord_eq_euclideanMonomial w]
    refine euclideanMonomial_mem_euclideanPolySubspace ?_
    simp_rw [Finset.sum_apply]; rw [Finset.sum_comm]; simp
  have hdiag_n := monotone_euclideanPolySubspace d
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hdiag
  simpa [sub_eq_add_neg] using
    comp_linearMap_add_mem_euclideanPolySubspace hdiag_n LinearMap.id (-y)

private lemma hasDerivWithinAt_iteratedFDerivWithin_segment {d : ℕ}
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ψ) (hU : UniqueDiffOn ℝ Ψ)
    {n k : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ (n + 1) g Ψ)
    (hk : k ≤ n) {y w : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Ψ) (hw : w ∈ Ψ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun s : ℝ ↦ iteratedFDerivWithin ℝ k g Ψ (y + s • (w - y)) (fun _ ↦ w - y))
      (iteratedFDerivWithin ℝ (k + 1) g Ψ (y + t • (w - y)) (fun _ ↦ w - y))
      (Set.Icc 0 1) t := by
  have hmaps : Set.MapsTo (fun s : ℝ ↦ y + s • (w - y)) (Set.Icc 0 1) Ψ :=
    fun _ hs ↦ add_smul_sub_mem_of_convex hconv hy hw hs
  have hlt : (k : WithTop ℕ∞) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le hk
  have hdiff := (hg.differentiableOn_iteratedFDerivWithin hlt hU _ (hmaps ht)).hasFDerivWithinAt
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ
    (fun _ ↦ w - y)
  have hγ : HasDerivWithinAt (fun s : ℝ ↦ y + s • (w - y)) (w - y) (Set.Icc 0 1) t := by
    simpa using ((hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)).smul_const (w - y)).const_add y
  exact (ev.hasFDerivAt.comp_hasFDerivWithinAt (y + t • (w - y)) hdiff).comp_hasDerivWithinAt
    t hγ hmaps

private lemma continuousOn_iteratedFDerivWithin_segment {d : ℕ}
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ψ) (hU : UniqueDiffOn ℝ Ψ)
    {m k : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ m g Ψ)
    (hk : k ≤ m) {y w : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Ψ) (hw : w ∈ Ψ) :
    ContinuousOn
      (fun s : ℝ ↦ iteratedFDerivWithin ℝ k g Ψ (y + s • (w - y)) (fun _ ↦ w - y))
      (Set.Icc 0 1) := by
  have hmaps : Set.MapsTo (fun s : ℝ ↦ y + s • (w - y)) (Set.Icc 0 1) Ψ :=
    fun _ hs ↦ add_smul_sub_mem_of_convex hconv hy hw hs
  exact ((hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hU).comp
    (by fun_prop : Continuous fun s : ℝ ↦ y + s • (w - y)).continuousOn hmaps).eval_const _

/-- **Taylor formula with integral remainder on convex domains**: if `Ψ` is convex with nonempty
interior, `1 ≤ m`, and `g` is $C^m$ within `Ψ`, then for all `y, w ∈ Ψ`,
$g(w) - T_{m-1}^\Psi[g; y](w) = \frac{1}{(m - 1)!} \int_0^1 (1 - t)^{m-1}
  D_\Psi^m g(y + t(w - y))(w - y, \dots, w - y)\,\mathrm{d}t$. -/
theorem sub_taylorPolyWithin_eq_integral {d m : ℕ} (hm : 1 ≤ m)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ m g Ψ)
    {y w : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Ψ) (hw : w ∈ Ψ) :
    g w - taylorPolyWithin (m - 1) Ψ y g w = ((m - 1).factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
      (1 - t) ^ (m - 1) * iteratedFDerivWithin ℝ m g Ψ (y + t • (w - y)) (fun _ ↦ w - y) := by
  have hU : UniqueDiffOn ℝ Ψ := uniqueDiffOn_convex hconv hint
  rcases m with _ | n; · omega
  simp only [Nat.add_sub_cancel]
  suffices h : ∀ k : ℕ, ContDiffOn ℝ (k + 1 : ℕ) g Ψ → g w = taylorPolyWithin k Ψ y g w +
      (k.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ k * iteratedFDerivWithin ℝ (k + 1) g Ψ (y + t • (w - y)) (fun _ ↦ w - y) by
    linarith [h n hg]
  intro k; induction k with
  | zero =>
    intro hgk
    have hcont0 := continuousOn_iteratedFDerivWithin_segment hconv hU hgk (Nat.zero_le 1) hy hw
    have hcont1 := continuousOn_iteratedFDerivWithin_segment hconv hU hgk le_rfl hy hw
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt
        (fun s : ℝ ↦ iteratedFDerivWithin ℝ 0 g Ψ (y + s • (w - y)) (fun _ ↦ w - y))
        (iteratedFDerivWithin ℝ 1 g Ψ (y + t • (w - y)) (fun _ ↦ w - y)) (Set.Ioi t) t :=
      fun t ht ↦ (hasDerivWithinAt_iteratedFDerivWithin_segment hconv hU hgk le_rfl hy hw
        (Set.Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcont0
      hderiv (hcont1.mono (by simp)).intervalIntegrable
    simp only [taylorPolyWithin_def, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, pow_zero, zero_add, iteratedFDerivWithin_zero_apply,
      zero_smul, add_zero, one_smul, add_sub_cancel] at hftc ⊢; linarith
  | succ k ih =>
    intro hgk
    have hprev := ih (hgk.of_le (by exact_mod_cast Nat.le_succ (k + 1)))
    let u : ℕ → ℝ → ℝ := fun j t ↦ (j.factorial : ℝ)⁻¹ * (1 - t) ^ j
    let v : ℕ → ℝ → ℝ :=
      fun j t ↦ iteratedFDerivWithin ℝ j g Ψ (y + t • (w - y)) (fun _ ↦ w - y)
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivWithinAt (u (k + 1)) (-u k t) (Set.uIcc 0 1) t := fun t _ ↦ by
      have hcoef : -((k.factorial : ℝ)⁻¹ * (1 - t) ^ k) =
          ((k + 1).factorial : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * (1 - t) ^ k * (-1)) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
      dsimp only [u]; rw [hcoef]
      exact (((hasDerivAt_id t).const_sub 1).pow (k + 1) |>.const_mul
        (((k + 1).factorial : ℝ)⁻¹)).hasDerivWithinAt.congr_deriv (by simp)
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivWithinAt (v (k + 1)) (v (k + 2) t) (Set.uIcc 0 1) t := by
      rw [Set.uIcc_of_le zero_le_one]
      exact fun t ht ↦ hasDerivWithinAt_iteratedFDerivWithin_segment hconv hU hgk le_rfl hy hw ht
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv
      ((by fun_prop : Continuous fun t ↦ -u k t).intervalIntegrable 0 1)
      (((continuousOn_iteratedFDerivWithin_segment hconv hU hgk le_rfl hy hw).mono
        (by simp)).intervalIntegrable)
    have hbdry : u (k + 1) 1 * v (k + 1) 1 - u (k + 1) 0 * v (k + 1) 0 =
        -((k + 1).factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ (k + 1) g Ψ y (fun _ ↦ w - y) := by
      simp [u, v]
    have hint_neg : (∫ t in (0 : ℝ)..1, -u k t * v (k + 1) t) =
        -(k.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ k * v (k + 1) t := by
      have hfun : (fun t ↦ -u k t * v (k + 1) t) =
          fun t ↦ -(k.factorial : ℝ)⁻¹ * ((1 - t) ^ k * v (k + 1) t) := by ext t; dsimp [u]; ring
      rw [hfun, intervalIntegral.integral_const_mul]
    have hint_lhs : (∫ t in (0 : ℝ)..1, u (k + 1) t * v (k + 2) t) =
        ((k + 1).factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ (k + 1) * v (k + 2) t := by
      simp_rw [u, mul_assoc, intervalIntegral.integral_const_mul]
    rw [hbdry, hint_neg, hint_lhs] at hibp
    rw [taylorPolyWithin_def] at hprev ⊢
    rw [Finset.sum_range_succ]; dsimp only [v] at hibp; linarith

private lemma sum_abs_le_sqrt_mul_norm {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, |z i| ≤ Real.sqrt d * ‖z‖ := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ |z i|)
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hinner : ⟪u, ones⟫_ℝ = ∑ i : Fin d, |z i| := by
    simp [u, ones, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hu_norm : ‖u‖ = ‖z‖ := by simp [u, EuclideanSpace.norm_eq]
  have hones_norm : ‖ones‖ = Real.sqrt d := by simp [ones, EuclideanSpace.norm_eq]
  have hcs := real_inner_le_norm u ones
  rwa [hinner, hu_norm, hones_norm, mul_comm] at hcs

private lemma sum_prod_words_eq_sum_pow {d m : ℕ} (a : Fin d → ℝ) :
    (∑ w : Fin m → Fin d, ∏ r : Fin m, a (w r)) = (∑ i : Fin d, a i) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin d)).sum_comp]
    simp_rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

/-- **Multi-index Taylor remainder bound on convex domains**: if `Ψ` is convex with nonempty
interior, `1 ≤ m`, `g` is $C^m$ within `Ψ`, `y, w ∈ Ψ`, and
`|multiDerivWithin Ψ β g (y + t • (w - y))| ≤ M` for all `β` and `t ∈ [0, 1]` (`0 ≤ M`), then
$|g(w) - T_{m-1}^\Psi[g; y](w)| \le \frac{(\sqrt{d})^m}{m!}\,\|w - y\|^m\,M$. -/
theorem abs_sub_taylorPolyWithin_le {d m : ℕ} (hm : 1 ≤ m)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ m g Ψ)
    {y w : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Ψ) (hw : w ∈ Ψ) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ β : MultiIndex d m, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |multiDerivWithin Ψ β g (y + t • (w - y))| ≤ M) :
    |g w - taylorPolyWithin (m - 1) Ψ y g w| ≤
      ((Real.sqrt d) ^ m / (m.factorial : ℝ)) * ‖w - y‖ ^ m * M := by
  rw [sub_taylorPolyWithin_eq_integral hm hconv hint hg hy hw, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m - 1).factorial : ℝ)⁻¹)]
  set B : ℝ := (Real.sqrt d) ^ m * ‖w - y‖ ^ m * M
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedFDerivWithin ℝ m g Ψ (y + t • (w - y)) (fun _ ↦ w - y)| ≤ B := fun t ht ↦ by
    have hξ : y + t • (w - y) ∈ Ψ := add_smul_sub_mem_of_convex hconv hy hw ht
    rw [continuousMultilinearMap_apply_const_eq_sum_single]
    calc |∑ w₀ : Fin m → Fin d, (∏ r : Fin m, (w - y) (w₀ r)) *
            iteratedFDerivWithin ℝ m g Ψ (y + t • (w - y))
              (fun r ↦ EuclideanSpace.single (w₀ r) 1)|
        ≤ ∑ w₀ : Fin m → Fin d, |(∏ r : Fin m, (w - y) (w₀ r)) *
            iteratedFDerivWithin ℝ m g Ψ (y + t • (w - y))
              (fun r ↦ EuclideanSpace.single (w₀ r) 1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w₀ : Fin m → Fin d, (∏ r : Fin m, |(w - y) (w₀ r)|) *
            |multiDerivWithin Ψ (wordMultiIndex w₀) g (y + t • (w - y))| :=
          Finset.sum_congr rfl fun w₀ _ ↦ by
            rw [abs_mul, Finset.abs_prod,
              iteratedFDerivWithin_single_eq_multiDerivWithin hconv hint hg w₀ hξ]
      _ ≤ ∑ w₀ : Fin m → Fin d, (∏ r : Fin m, |(w - y) (w₀ r)|) * M :=
          Finset.sum_le_sum fun w₀ _ ↦ mul_le_mul_of_nonneg_left (hM (wordMultiIndex w₀) t ht)
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      _ = (∑ i : Fin d, |(w - y) i|) ^ m * M := by
          rw [← Finset.sum_mul, sum_prod_words_eq_sum_pow (fun i : Fin d ↦ |(w - y) i|)]
      _ ≤ (Real.sqrt d * ‖w - y‖) ^ m * M := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (sum_abs_le_sqrt_mul_norm (w - y)) m) hM_nonneg
      _ = B := by dsimp [B]; rw [mul_pow]
  have hint_le : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) *
      iteratedFDerivWithin ℝ m g Ψ (y + t • (w - y)) (fun _ ↦ w - y)‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * B := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ (m - 1) * B).intervalIntegrable 0 1)
    filter_upwards with t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht'.2) _)]
    exact mul_le_mul_of_nonneg_left (hpoint t ht') (pow_nonneg (sub_nonneg.mpr ht'.2) _)
  rcases m with _ | n; · omega
  simp only [Nat.add_sub_cancel] at hint_le ⊢
  have hint_eval : (∫ t in (0 : ℝ)..1, (1 - t) ^ n * B) = ((n + 1 : ℕ) : ℝ)⁻¹ * B := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -((n + 1 : ℕ) : ℝ)⁻¹ * (1 - s) ^ (n + 1)) ((1 - t) ^ n) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
          by simpa using (hasDerivAt_id t).const_sub 1
        refine ((h1.pow (n + 1)).const_mul (-((n + 1 : ℕ) : ℝ)⁻¹)).congr_deriv ?_
        simp only [Nat.add_sub_cancel]
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ n).intervalIntegrable 0 1)]; simp
  rw [← Real.norm_eq_abs]
  have hfac : (n.factorial : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ)⁻¹ * B) =
      ((Real.sqrt d) ^ (n + 1) / ((n + 1).factorial : ℝ)) * ‖w - y‖ ^ (n + 1) * M := by
    simp only [Nat.factorial_succ, Nat.cast_mul, B]; field_simp
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by rw [hint_eval, hfac])

end RadialBasis

/-! ### 3. Power-Function and Native-Space Fill-Distance Error Bounds -/

namespace RKHS

private lemma rkhs_kernel_one_symm {Ω : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] (a b : Ω) :
    RKHS.kernel H a b 1 = RKHS.kernel H b a 1 := by
  have h := (RKHS.kernel_inner H a b (1 : ℝ) (1 : ℝ)).trans
    ((real_inner_comm _ _).trans (RKHS.kernel_inner H b a (1 : ℝ) (1 : ℝ)).symm)
  simpa using h

private lemma abs_sum_mul_le_of_support {ι : Type*} [Fintype ι] {u a : ι → ℝ} {C₁ M : ℝ}
    (hM : 0 ≤ M) (hl1 : ∑ j, |u j| ≤ C₁) (ha : ∀ j, u j ≠ 0 → |a j| ≤ M) :
    |∑ j, u j * a j| ≤ C₁ * M := by
  calc |∑ j, u j * a j| ≤ ∑ j, |u j * a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |u j| * M := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; by_cases hj : u j = 0
        · simp [hj]
        · exact mul_le_mul_of_nonneg_left (ha j hj) (abs_nonneg _)
    _ = (∑ j, |u j|) * M := (Finset.sum_mul ..).symm
    _ ≤ C₁ * M := mul_le_mul_of_nonneg_right hl1 hM

private lemma powerFunction_sq_le_of_localReproduction {d m : ℕ} (hm : 1 ≤ m)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ψ ℝ]
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ_eq : ∀ a b : Ψ, RKHS.kernel H a b 1 = κ a.val b.val)
    {ι : Type*} [Fintype ι] (x : ι → Ψ) (y : Ψ) {u : ι → ℝ} {C₁ r : ℝ} (hC₁ : 0 ≤ C₁) (hr : 0 < r)
    (hrepro : ∀ p ∈ RadialBasis.euclideanPolySubspace d (m - 1), ∑ j, u j * p (x j).val = p y.val)
    (hl1 : ∑ j, |u j| ≤ C₁) (hsupp : ∀ j, u j ≠ 0 → (x j).val ∈ Metric.ball y.val r)
    (hκ_sec : ∀ v ∈ Ψ ∩ Metric.ball y.val r, ContDiffOn ℝ m (κ v) Ψ)
    (hbdd : ∀ β : RadialBasis.MultiIndex d m,
      BddAbove ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |RadialBasis.multiDerivWithin Ψ β (κ p.1) p.2|) ''
        ((Ψ ∩ Metric.ball y.val r) ×ˢ (Ψ ∩ Metric.ball y.val r)))) :
    (RKHS.powerFunction H x y) ^ 2 ≤ C₁ * (1 + C₁) * (((Real.sqrt d) ^ m / (m.factorial : ℝ)) *
      r ^ m * RadialBasis.secondArgDerivMax m Ψ (Ψ ∩ Metric.ball y.val r) κ) := by
  let S := Ψ ∩ Metric.ball y.val r
  let Mκ := RadialBasis.secondArgDerivMax m Ψ S κ
  have hMκ_nonneg : 0 ≤ Mκ := RadialBasis.secondArgDerivMax_nonneg m Ψ S κ
  set B : ℝ := ((Real.sqrt d) ^ m / (m.factorial : ℝ)) * r ^ m * Mκ
  have hB_nonneg : 0 ≤ B := by positivity
  have hκ_symm : ∀ a b : Ψ, κ a.val b.val = κ b.val a.val := fun a b ↦ by
    rw [← hκ_eq a b, ← hκ_eq b a, rkhs_kernel_one_symm]
  have hy_mem_S : y.val ∈ S := ⟨y.property, Metric.mem_ball_self hr⟩
  have hS_conv : Convex ℝ S := hconv.inter (convex_ball y.val r)
  have hres_le : ∀ v ∈ S, |κ v y.val - ∑ j : ι, u j * κ v (x j).val| ≤ C₁ * B := fun v hv ↦ by
    let P := RadialBasis.taylorPolyWithin (m - 1) Ψ y.val (κ v)
    have hP_repro : ∑ j : ι, u j * P (x j).val = κ v y.val := by
      rw [hrepro P (RadialBasis.taylorPolyWithin_mem_euclideanPolySubspace _ _ _ _)]
      exact RadialBasis.taylorPolyWithin_self (m - 1) Ψ y.val (κ v)
    have hrewrite : κ v y.val - ∑ j : ι, u j * κ v (x j).val =
        -∑ j : ι, u j * (κ v (x j).val - P (x j).val) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hP_repro]; ring
    rw [hrewrite, abs_neg]; refine abs_sum_mul_le_of_support hB_nonneg hl1 fun j huj ↦ ?_
    have hxj_ball : (x j).val ∈ Metric.ball y.val r := hsupp j huj
    have hxj_norm : ‖(x j).val - y.val‖ ≤ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hxj_ball; exact hxj_ball.le
    have htay := RadialBasis.abs_sub_taylorPolyWithin_le hm hconv hint (hκ_sec v hv)
      y.property (x j).property hMκ_nonneg fun β t ht ↦
      RadialBasis.abs_multiDerivWithin_le_secondArgDerivMax hbdd β hv
        (add_smul_sub_mem_of_convex hS_conv hy_mem_S ⟨(x j).property, hxj_ball⟩ ht)
    exact htay.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hxj_norm m) (by positivity)) hMκ_nonneg)
  have hp_le_norm : RKHS.powerFunction H x y ≤
      ‖RKHS.kerFun H y 1 - ∑ j : ι, u j • RKHS.kerFun H (x j) 1‖ := by
    rw [RKHS.powerFunction_def]
    exact csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨u, rfl⟩
  have hnorm_sq : ‖RKHS.kerFun H y 1 - ∑ j : ι, u j • RKHS.kerFun H (x j) 1‖ ^ 2 =
      (κ y.val y.val - ∑ j : ι, u j * κ y.val (x j).val) -
        ∑ i : ι, u i * (κ (x i).val y.val - ∑ j : ι, u j * κ (x i).val (x j).val) := by
    have hq := RKHS.norm_quadratureErrorCLM_sq (RKHS.kerFun H y 1) x u
    rw [RKHS.norm_quadratureErrorCLM_eq, RKHS.quadratureRepresenter_def] at hq
    have hyy : ‖RKHS.kerFun H y 1‖ ^ 2 = κ y.val y.val := by
      rw [← real_inner_self_eq_norm_sq]
      have hi := RKHS.kernel_inner H y y (1 : ℝ) (1 : ℝ); rw [hκ_eq y y] at hi; simpa using hi.symm
    have hyx : ∀ j : ι, (RKHS.kerFun H y 1) (x j) = κ y.val (x j).val := fun j ↦ by
      rw [RKHS.kerFun_apply, rkhs_kernel_one_symm, hκ_eq]
    simp_rw [hyy, hyx, hκ_eq] at hq
    have hsym_sum : (∑ i : ι, u i * κ (x i).val y.val) = ∑ j : ι, u j * κ y.val (x j).val :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hκ_symm (x i) y]
    have hsplit : (∑ i : ι, u i * (κ (x i).val y.val - ∑ j : ι, u j * κ (x i).val (x j).val)) =
        (∑ i : ι, u i * κ (x i).val y.val) -
            ∑ i : ι, ∑ j : ι, u i * u j * κ (x i).val (x j).val := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hq, hsplit, hsym_sum]; ring
  have hsum2_le := abs_sum_mul_le_of_support (mul_nonneg hC₁ hB_nonneg) hl1 fun i hui ↦
    hres_le (x i).val ⟨(x i).property, hsupp i hui⟩
  have hsq_le := pow_le_pow_left₀ (RKHS.powerFunction_nonneg x y) hp_le_norm 2
  have hrhs_le : ‖RKHS.kerFun H y 1 - ∑ j : ι, u j • RKHS.kerFun H (x j) 1‖ ^ 2 ≤
      C₁ * B + C₁ * (C₁ * B) := by
    rw [hnorm_sq]
    exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (hres_le y.val hy_mem_S) hsum2_le))
  exact hsq_le.trans (hrhs_le.trans_eq (by ring))

/-- **Kernel-Uniform Power-Function Fill-Distance Bound**: on any compact convex domain
`Ψ ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with nonempty interior and `1 ≤ m`, there exist
`h₀ > 0`, `C₂ > 0`, and `C > 0` depending **only** on `(d, m, Ψ)` such that for every real RKHS
`H` on `Ψ` whose kernel agrees on `Ψ × Ψ` with `κ` satisfying
`ContDiffOn ℝ m (Function.uncurry κ) (Ψ ×ˢ Ψ)`, every finite nonempty `x : ι → Ψ` with `h ≤ h₀`,
and every `y : Ψ`, $P_X(y) \le C\,h^{m / 2}\,\sqrt{C_\kappa(y)}$ on `Ψ ∩ B(y, C₂ h)`. -/
theorem exists_powerFunction_le_fillDistance_rpow_uniform {d m : ℕ} [NeZero d] (hm : 1 ≤ m)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hcomp : IsCompact Ψ) (hconv : Convex ℝ Ψ)
    (hint : (interior Ψ).Nonempty) :
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0,
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H Ψ ℝ] {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ a b : Ψ, RKHS.kernel H a b 1 = κ a.val b.val) →
        ContDiffOn ℝ m (Function.uncurry κ) (Ψ ×ˢ Ψ) →
        ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
          Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ ≤ h₀ → ∀ y : Ψ,
            RKHS.powerFunction H x y ≤
              C * (Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ) ^ ((m : ℝ) / 2) *
                Real.sqrt (RadialBasis.secondArgDerivMax m Ψ (Ψ ∩ Metric.ball y.val
                  (C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ)) κ) := by
  obtain ⟨R, hR, θ, hθ, hcone⟩ := hconv.exists_hasInteriorConeCondition hcomp.isBounded hint
  obtain ⟨h₀, hh₀, C₂, hC₂, hrepro_uni⟩ :=
    RadialBasis.exists_localPolyReproduction_uniform_of_interiorCone d (m - 1) hR hθ
  have hsqrt_d_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  let A : ℝ := 6 * ((Real.sqrt d) ^ m / (m.factorial : ℝ)) * C₂ ^ m
  have hA_pos : 0 < A := by positivity
  let C : ℝ := Real.sqrt A
  refine ⟨h₀, hh₀, C₂, hC₂, C, Real.sqrt_pos.mpr hA_pos, ?_⟩
  intro H _ _ _ _ κ hκ_eq hκ_smooth ι _ _ x hh_le y
  set h := Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ
  have hh_pos : 0 < h := Metric.fillDistance_pos_of_hasInteriorConeCondition hcone
    hcomp.isBounded ⟨y.val, y.property⟩ (fun j ↦ (x j).val)
  obtain ⟨u, hrepro, hl1, hsupp⟩ :=
    hrepro_uni hcone hcomp.isBounded (fun j ↦ (x j).val) hh_le y.val y.property
  have hκ_sec : ∀ v ∈ Ψ ∩ Metric.ball y.val (C₂ * h), ContDiffOn ℝ m (κ v) Ψ := fun v hv ↦
    hκ_smooth.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) fun w hw ↦ ⟨hv.1, hw⟩
  have hbdd := fun β ↦ RadialBasis.bddAbove_multiDerivWithin_secondArg_of_subset hcomp hconv hint
    (Set.inter_subset_left : Ψ ∩ Metric.ball y.val (C₂ * h) ⊆ Ψ) β hκ_smooth
  have hsq := powerFunction_sq_le_of_localReproduction hm hconv hint hκ_eq x y
    (by norm_num : (0 : ℝ) ≤ 2) (mul_pos hC₂ hh_pos) hrepro hl1 hsupp hκ_sec hbdd
  set Mκ := RadialBasis.secondArgDerivMax m Ψ (Ψ ∩ Metric.ball y.val (C₂ * h)) κ
  have hMκ_nonneg : 0 ≤ Mκ := RadialBasis.secondArgDerivMax_nonneg _ _ _ _
  have hrpow_sq : (h ^ ((m : ℝ) / 2)) ^ 2 = h ^ m := by
    rw [← Real.rpow_natCast (h ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul hh_pos.le]
    push_cast; rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hrhs_eq : (2 : ℝ) * (1 + 2) *
      (((Real.sqrt d) ^ m / (m.factorial : ℝ)) * (C₂ * h) ^ m * Mκ) =
      (C * h ^ ((m : ℝ) / 2) * Real.sqrt Mκ) ^ 2 := by
    calc (2 : ℝ) * (1 + 2) * (((Real.sqrt d) ^ m / (m.factorial : ℝ)) * (C₂ * h) ^ m * Mκ)
        = A * h ^ m * Mκ := by dsimp [A]; rw [mul_pow]; ring
      _ = C ^ 2 * (h ^ ((m : ℝ) / 2)) ^ 2 * (Real.sqrt Mκ) ^ 2 := by
          rw [Real.sq_sqrt hA_pos.le, hrpow_sq, Real.sq_sqrt hMκ_nonneg]
      _ = (C * h ^ ((m : ℝ) / 2) * Real.sqrt Mκ) ^ 2 := by ring
  exact (sq_le_sq₀ (RKHS.powerFunction_nonneg x y) (by positivity)).mp (hsq.trans_eq hrhs_eq)

section ConvexDomainRKHS

variable {d : ℕ} [NeZero d] {Ψ : Set (EuclideanSpace ℝ (Fin d))}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ψ ℝ]
  {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Power-Function Fill-Distance Bound (Open-Ball Form)**: for `d ≥ 1`, `1 ≤ m`, and a $C^m$
kernel `κ` on a compact convex domain `Ψ` with nonempty interior, there exist `h₀ > 0`, `C₂ > 0`,
and `C > 0` bounding `RKHS.powerFunction H x y` over `Ψ ∩ B(y, C₂ h)` at rate $O(h^{m / 2})$. -/
theorem exists_powerFunction_le_fillDistance_rpow {m : ℕ} (hm : 1 ≤ m)
    (hcomp : IsCompact Ψ) (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    (hκ_eq : ∀ a b : Ψ, RKHS.kernel H a b 1 = κ a.val b.val)
    (hκ_smooth : ContDiffOn ℝ m (Function.uncurry κ) (Ψ ×ˢ Ψ)) :
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
      Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ ≤ h₀ → ∀ y : Ψ,
        RKHS.powerFunction H x y ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ) ^ ((m : ℝ) / 2) *
            Real.sqrt (RadialBasis.secondArgDerivMax m Ψ (Ψ ∩ Metric.ball y.val
              (C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ)) κ) := by
  obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, huni⟩ :=
    exists_powerFunction_le_fillDistance_rpow_uniform hm hcomp hconv hint
  exact ⟨h₀, hh₀, C₂, hC₂, C, hC, fun {ι} _ _ x hh y ↦ huni hκ_eq hκ_smooth x hh y⟩

/-- **Power-Function Fill-Distance Bound (Closed-Ball Form)**: under the hypotheses of
`exists_powerFunction_le_fillDistance_rpow`, for every radius `ρ ≥ C₂ h`, `RKHS.powerFunction H x y`
is bounded using `secondArgDerivMax m Ψ (Ψ ∩ closedBall y ρ) κ`. -/
theorem exists_powerFunction_le_fillDistance_rpow_closedBall {m : ℕ} (hm : 1 ≤ m)
    (hcomp : IsCompact Ψ) (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    (hκ_eq : ∀ a b : Ψ, RKHS.kernel H a b 1 = κ a.val b.val)
    (hκ_smooth : ContDiffOn ℝ m (Function.uncurry κ) (Ψ ×ˢ Ψ)) :
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
      Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ ≤ h₀ →
      ∀ (y : Ψ) {ρ : ℝ}, C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ ≤ ρ →
        RKHS.powerFunction H x y ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ) ^ ((m : ℝ) / 2) *
            Real.sqrt (RadialBasis.secondArgDerivMax m Ψ (Ψ ∩ Metric.closedBall y.val ρ) κ) := by
  obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, hopen⟩ :=
    exists_powerFunction_le_fillDistance_rpow hm hcomp hconv hint hκ_eq hκ_smooth
  refine ⟨h₀, hh₀, C₂, hC₂, C, hC, fun {ι} _ _ x hh y {ρ} hρ ↦ (hopen x hh y).trans ?_⟩
  have hsub : Ψ ∩ Metric.ball y.val (C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ) ⊆
      Ψ ∩ Metric.closedBall y.val ρ := Set.inter_subset_inter_right Ψ
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρ))
  have hbdd := fun β ↦ RadialBasis.bddAbove_multiDerivWithin_secondArg_of_subset hcomp hconv hint
    (Set.inter_subset_left : Ψ ∩ Metric.closedBall y.val ρ ⊆ Ψ) β hκ_smooth
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (RadialBasis.secondArgDerivMax_mono hsub hbdd))
    (mul_nonneg hC.le (Real.rpow_nonneg (Metric.fillDistance_nonneg _ _) _))

/-- **Pointwise Native-Space Interpolation Error Bounds ($C^m$ Closed-Ball Form)**: for `1 ≤ m` on
a compact convex domain `Ψ` with nonempty interior, any `s : H` interpolating `f : H` at `x : ι → Ψ`
satisfies `|f y - s y| ≤ C * h ^ (m / 2) * √(C_κ(y)) * ‖f - s‖`, and `≤ ... * ‖f‖` when
`s ∈ nodalSubspace H x`. -/
theorem exists_abs_sub_le_fillDistance_rpow {m : ℕ} (hm : 1 ≤ m)
    (hcomp : IsCompact Ψ) (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    (hκ_eq : ∀ a b : Ψ, RKHS.kernel H a b 1 = κ a.val b.val)
    (hκ_smooth : ContDiffOn ℝ m (Function.uncurry κ) (Ψ ×ˢ Ψ)) :
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
      Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ ≤ h₀ →
      ∀ (y : Ψ) {ρ : ℝ}, C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ ≤ ρ →
        (∀ f s : H, (∀ j, s (x j) = f (x j)) → |f y - s y| ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ) ^ ((m : ℝ) / 2) *
            Real.sqrt (RadialBasis.secondArgDerivMax m Ψ (Ψ ∩ Metric.closedBall y.val ρ) κ) *
            ‖f - s‖) ∧
        (∀ f s : H, s ∈ RKHS.nodalSubspace H x → (∀ j, s (x j) = f (x j)) → |f y - s y| ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ) ^ ((m : ℝ) / 2) *
            Real.sqrt (RadialBasis.secondArgDerivMax m Ψ (Ψ ∩ Metric.closedBall y.val ρ) κ) *
            ‖f‖) := by
  obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, hpow⟩ :=
    exists_powerFunction_le_fillDistance_rpow_closedBall hm hcomp hconv hint hκ_eq hκ_smooth
  refine ⟨h₀, hh₀, C₂, hC₂, C, hC,
    fun {ι} _ _ x hh y {ρ} hρ ↦ ⟨fun f s hinterp ↦ ?_, fun f s hs hinterp ↦ ?_⟩⟩
  · exact (RKHS.abs_sub_apply_le_powerFunction_mul_norm_sub hinterp y).trans
      (mul_le_mul_of_nonneg_right (hpow x hh y hρ) (norm_nonneg _))
  · exact (RKHS.abs_sub_apply_le_powerFunction_mul_norm hs hinterp y).trans
      (mul_le_mul_of_nonneg_right (hpow x hh y hρ) (norm_nonneg _))

/-- **Even-Order $C^{2\gamma}$ Power-Function Fill-Distance Bound**: for `d ≥ 1`, `1 ≤ γ`, and a
kernel `κ` of class $C^{2\gamma}$ on `Ψ ×ˢ Ψ` over a compact convex domain `Ψ` with nonempty
interior, `RKHS.powerFunction H x y` decays at the natural-number rate $O(h^\gamma)$. -/
theorem exists_powerFunction_le_fillDistance_pow {γ : ℕ} (hγ : 1 ≤ γ)
    (hcomp : IsCompact Ψ) (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    (hκ_eq : ∀ a b : Ψ, RKHS.kernel H a b 1 = κ a.val b.val)
    (hκ_smooth : ContDiffOn ℝ (2 * γ : ℕ) (Function.uncurry κ) (Ψ ×ˢ Ψ)) :
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
      Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ ≤ h₀ → ∀ y : Ψ,
        RKHS.powerFunction H x y ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ) ^ γ *
            Real.sqrt (RadialBasis.secondArgDerivMax (2 * γ) Ψ (Ψ ∩ Metric.ball y.val
              (C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ)) κ) := by
  have hm : 1 ≤ 2 * γ := by omega
  obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, hopen⟩ :=
    exists_powerFunction_le_fillDistance_rpow hm hcomp hconv hint hκ_eq hκ_smooth
  refine ⟨h₀, hh₀, C₂, hC₂, C, hC, fun {ι} _ _ x hh y ↦ (hopen x hh y).trans_eq ?_⟩
  have hexp : ((2 * γ : ℕ) : ℝ) / 2 = (γ : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

/-- **Even-Order $C^{2\gamma}$ Pointwise Native-Space Interpolation Error Bounds**: under the
hypotheses of `exists_powerFunction_le_fillDistance_pow`, every `s : H` interpolating `f : H` at
`x : ι → Ψ` satisfies `|f y - s y| ≤ C * h ^ γ * √(C_κ(y)) * ‖f - s‖`, and `≤ ... * ‖f‖` when
`s ∈ nodalSubspace H x`. -/
theorem exists_abs_sub_le_fillDistance_pow {γ : ℕ} (hγ : 1 ≤ γ)
    (hcomp : IsCompact Ψ) (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    (hκ_eq : ∀ a b : Ψ, RKHS.kernel H a b 1 = κ a.val b.val)
    (hκ_smooth : ContDiffOn ℝ (2 * γ : ℕ) (Function.uncurry κ) (Ψ ×ˢ Ψ)) :
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
      Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ ≤ h₀ → ∀ y : Ψ,
        (∀ f s : H, (∀ j, s (x j) = f (x j)) → |f y - s y| ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ) ^ γ *
            Real.sqrt (RadialBasis.secondArgDerivMax (2 * γ) Ψ (Ψ ∩ Metric.ball y.val
              (C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ)) κ) * ‖f - s‖) ∧
        (∀ f s : H, s ∈ RKHS.nodalSubspace H x → (∀ j, s (x j) = f (x j)) → |f y - s y| ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ) ^ γ *
            Real.sqrt (RadialBasis.secondArgDerivMax (2 * γ) Ψ (Ψ ∩ Metric.ball y.val
              (C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ)) κ) * ‖f‖) := by
  obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, hpow⟩ :=
    exists_powerFunction_le_fillDistance_pow hγ hcomp hconv hint hκ_eq hκ_smooth
  refine ⟨h₀, hh₀, C₂, hC₂, C, hC,
    fun {ι} _ _ x hh y ↦ ⟨fun f s hinterp ↦ ?_, fun f s hs hinterp ↦ ?_⟩⟩
  · exact (RKHS.abs_sub_apply_le_powerFunction_mul_norm_sub hinterp y).trans
      (mul_le_mul_of_nonneg_right (hpow x hh y) (norm_nonneg _))
  · exact (RKHS.abs_sub_apply_le_powerFunction_mul_norm hs hinterp y).trans
      (mul_le_mul_of_nonneg_right (hpow x hh y) (norm_nonneg _))

end ConvexDomainRKHS

end RKHS

/-! ### 4. Gaussian Kernel Positive Semidefiniteness and Non-Vacuity Witness on $[0, 1]^d$ -/

namespace Matrix

/-- Every unconditionally strictly positive definite real kernel (`Matrix.IsStrictlyCPD ⊥ Φ`) is
positive semidefinite in the sense of `Matrix.PosSemidef`. -/
theorem IsStrictlyCPD.posSemidef {Ω : Type*} {Φ : Ω → Ω → ℝ}
    (hΦ : Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (Ω → ℝ)) Φ) : Matrix.PosSemidef Φ := by
  classical
  obtain ⟨hsymm, hcpd⟩ := Matrix.isStrictlyCPD_iff.mp hΦ
  refine ⟨Matrix.ext fun a b ↦ hsymm b a, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  · have hsupp_ne : w.support.Nonempty := Finsupp.support_nonempty_iff.mpr hw
    obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hsupp_ne)
    let e : Fin (N + 1) ≃ w.support := (finCongr hN.symm).trans w.support.equivFin.symm
    let x : Fin (N + 1) → Ω := fun j ↦ (e j).val
    let c : Fin (N + 1) → ℝ := fun j ↦ w (x j)
    have hc_ne : c ≠ 0 := by
      obtain ⟨a, ha⟩ := hsupp_ne; intro hc0
      exact (Finsupp.mem_support_iff.mp ha) (by simpa [c, x] using congrFun hc0 (e.symm ⟨a, ha⟩))
    have hpos := hcpd N x (Subtype.val_injective.comp e.injective) c hc_ne fun _ _ ↦ by simp_all
    have hsum_eq : (∑ j : Fin (N + 1), ∑ k : Fin (N + 1), c j * c k * Φ (x j) (x k)) =
        w.sum fun a wa ↦ w.sum fun b wb ↦ star wa * Φ a b * wb := by
      simp only [Finsupp.sum, ← Finset.sum_coe_sort w.support]; rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [c, x]; rw [star_trivial]; ring
    exact hpos.le.trans_eq hsum_eq

end Matrix

namespace RadialBasis

/-- For `0 < t`, `gaussianKernel t` is positive semidefinite on any finite-dimensional real inner
product space `V`. -/
theorem posSemidef_gaussianKernel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {t : ℝ} (ht : 0 < t) :
    Matrix.PosSemidef (gaussianKernel t (E := V)) :=
  (isStrictlyCPD_bot_gaussianKernel ht).posSemidef

/-- Joint $C^n$ smoothness of `Function.uncurry (gaussianKernel t)` on any real inner product
space `V`. -/
theorem contDiff_uncurry_gaussianKernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (t : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (Function.uncurry (gaussianKernel t (E := V))) := by
  have heq : Function.uncurry (gaussianKernel t (E := V)) =
      fun p : V × V ↦ Real.exp (-t * ⟪p.1 - p.2, p.1 - p.2⟫_ℝ) := by
    ext ⟨x, y⟩; rw [Function.uncurry_apply_pair, gaussianKernel_def, real_inner_self_eq_norm_sq]
  rw [heq]
  exact Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_fst.sub contDiff_snd).inner ℝ (contDiff_fst.sub contDiff_snd)))

end RadialBasis

namespace RKHS

/-- **Non-vacuity witness on the unit hypercube $[0, 1]^d$**: for `d ≥ 1`, `1 ≤ γ`, and `0 < t`,
the Kolmogorov native space of `RadialBasis.gaussianKernel t` restricted to `[0, 1]^d` satisfies all
hypotheses of `exists_powerFunction_le_fillDistance_pow`, yielding `h₀ > 0`, `C₂ > 0`, and `C > 0`
controlling the Gaussian power function at rate $O(h^\gamma)$ across `[0, 1]^d`. -/
theorem exists_powerFunction_le_fillDistance_pow_gaussian_Icc_pi (d : ℕ) [NeZero d]
    {γ : ℕ} (hγ : 1 ≤ γ) {t : ℝ} (ht : 0 < t) :
    let Ψ : Set (EuclideanSpace ℝ (Fin d)) :=
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}
    let hk : Matrix.PosSemidef (fun a b : Ψ ↦ RadialBasis.gaussianKernel t a.val b.val) :=
      (RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ht).submatrix
        Subtype.val
    let _ : RKHS ℝ hk.KolmogorovSpace Ψ ℝ := hk.rkhs
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
      Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ ≤ h₀ → ∀ y : Ψ,
        RKHS.powerFunction hk.KolmogorovSpace x y ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ) ^ γ *
            Real.sqrt (RadialBasis.secondArgDerivMax (2 * γ) Ψ (Ψ ∩ Metric.ball y.val
              (C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).val) Ψ))
              (RadialBasis.gaussianKernel t)) := by
  intro Ψ hk _
  exact exists_powerFunction_le_fillDistance_pow hγ (Metric.isCompact_Icc_pi d)
    (Metric.convex_Icc_pi d) (Metric.nonempty_interior_Icc_pi d)
    (fun a b ↦ hk.rkhs_kernel_one a b)
    (RadialBasis.contDiff_uncurry_gaussianKernel t (2 * γ : ℕ)).contDiffOn

end RKHS
