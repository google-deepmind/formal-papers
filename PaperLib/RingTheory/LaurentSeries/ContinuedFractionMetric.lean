module

public import PaperLib.RingTheory.LaurentSeries.ContinuedFractionAlg
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.RingTheory.LaurentSeries.Lattice

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Metric Theory of Continued Fractions on $z^{-1} K[\![z^{-1}]\!]$

Topological, measure-theoretic, and probabilistic theory of regular continued fractions in
$z^{-1} K[\![z^{-1}]\!] = U_1(K) \subseteq K(\!(z^{-1})\!)$ over any field $K$ and over a finite
field $F$, under standard Lean axioms: the carrier `LaurentSeries.FracIdeal`, the normalized
additive Haar probability measure `LaurentSeries.haarFracIdeal`, the Berthé–Nakada cylinder law
`LaurentSeries.cfCylinder_eq_coset_lattice` / `LaurentSeries.haarFracIdeal_cfCylinder`, mutual
independence of partial quotients, exact geometric degree distribution, expectation
$|F| / (|F| - 1)$, and the positive-characteristic Khinchin strong law.

## References

* Sanghoon Kwon, *Exact renewal laws for minimal common-denominator profiles in simultaneous
  Laurent-series approximation*, arXiv:2608.06299 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter HahnSeries MeasureTheory ProbabilityTheory
open scoped ENNReal Function LaurentSeries Polynomial Topology

namespace LaurentSeries

/-! ### 1. The Fractional-Ideal Carrier $z^{-1} K[\![z^{-1}]\!]$ -/

/-- The fractional ideal $z^{-1} K[\![z^{-1}]\!]$ of formal Laurent series at infinity vanishing
at all nonpositive exponents of $X = z^{-1}$. -/
def FracIdeal (K : Type*) [Field K] : Type _ :=
  ↥(TauCeti.LaurentSeries.lattice K K 1)

namespace FracIdeal

section Field

variable {K : Type*} [Field K]

/-- Additive commutative group structure on `FracIdeal K`. -/
instance instAddCommGroup : AddCommGroup (FracIdeal K) :=
  inferInstanceAs (AddCommGroup ↥(TauCeti.LaurentSeries.lattice K K 1))

/-- $K$-vector space structure on `FracIdeal K`. -/
instance instModule : Module K (FracIdeal K) :=
  inferInstanceAs (Module K ↥(TauCeti.LaurentSeries.lattice K K 1))

/-- Valuation subspace topology on `FracIdeal K`. -/
instance instTopologicalSpace : TopologicalSpace (FracIdeal K) :=
  inferInstanceAs (TopologicalSpace ↥(TauCeti.LaurentSeries.lattice K K 1))

/-- `FracIdeal K` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (FracIdeal K) :=
  inferInstanceAs (IsTopologicalAddGroup ↥(TauCeti.LaurentSeries.lattice K K 1))

/-- `FracIdeal K` is Hausdorff. -/
instance instT2Space : T2Space (FracIdeal K) :=
  inferInstanceAs (T2Space ↥(TauCeti.LaurentSeries.lattice K K 1))

/-- Borel $\sigma$-algebra on `FracIdeal K`. -/
instance instMeasurableSpace : MeasurableSpace (FracIdeal K) := borel (FracIdeal K)

/-- `FracIdeal K` carries the Borel $\sigma$-algebra of its valuation topology. -/
instance instBorelSpace : BorelSpace (FracIdeal K) := ⟨rfl⟩

/-- Underlying formal Laurent series of an element of `FracIdeal K`. -/
@[coe] def val (x : FracIdeal K) : LaurentSeries K := Subtype.val x

/-- Canonical coercion `FracIdeal K → LaurentSeries K`. -/
instance instCoeOut : CoeOut (FracIdeal K) (LaurentSeries K) := ⟨FracIdeal.val⟩

/-- Extensionality of elements of `FracIdeal K` via their underlying Laurent series. -/
@[ext] theorem ext {x y : FracIdeal K}
    (h : (x : LaurentSeries K) = (y : LaurentSeries K)) : x = y := by exact Subtype.ext h

/-- The coercion `FracIdeal K → LaurentSeries K` is injective. -/
theorem coe_injective : Function.Injective (FracIdeal.val (K := K)) := fun _ _ ↦ ext

/-- Every coerced element of `FracIdeal K` belongs to `TauCeti.LaurentSeries.lattice K K 1`. -/
theorem coe_mem_lattice (x : FracIdeal K) :
    (x : LaurentSeries K) ∈ TauCeti.LaurentSeries.lattice K K 1 := by exact x.property

@[simp, grind =] theorem coe_zero : ((0 : FracIdeal K) : LaurentSeries K) = 0 := by rfl

@[simp, grind =] theorem coe_eq_zero {x : FracIdeal K} : (x : LaurentSeries K) = 0 ↔ x = 0 :=
  ⟨fun h ↦ ext (h.trans coe_zero.symm), fun h ↦ h ▸ coe_zero⟩

@[simp, grind =] theorem coe_add (x y : FracIdeal K) :
    ((x + y : FracIdeal K) : LaurentSeries K) = (x : LaurentSeries K) + (y : LaurentSeries K) := by
  rfl

@[simp, grind =] theorem coe_neg (x : FracIdeal K) :
    ((-x : FracIdeal K) : LaurentSeries K) = -(x : LaurentSeries K) := by rfl

@[simp, grind =] theorem coe_sub (x y : FracIdeal K) :
    ((x - y : FracIdeal K) : LaurentSeries K) = (x : LaurentSeries K) - (y : LaurentSeries K) := by
  rfl

@[simp, grind =] theorem coe_smul (c : K) (x : FracIdeal K) :
    ((c • x : FracIdeal K) : LaurentSeries K) = c • (x : LaurentSeries K) := by rfl

/-- All coefficients of `x : FracIdeal K` below exponent $1$ vanish. -/
theorem coeff_coe_of_lt_one (x : FracIdeal K) {k : ℤ} (hk : k < 1) :
    (x : LaurentSeries K).coeff k = 0 :=
  TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice x.coe_mem_lattice hk

@[simp, grind =] theorem tailCutoffProj_coe (x : FracIdeal K) :
    tailCutoffProj K 1 (x : LaurentSeries K) = (x : LaurentSeries K) := by
  ext k; rw [coeff_tailCutoffProj]; split_ifs with hk
  · rfl
  · exact (x.coeff_coe_of_lt_one (not_le.mp hk)).symm

@[simp, grind =] theorem polyPartAtInf_coe (x : FracIdeal K) :
    polyPartAtInf (x : LaurentSeries K) = 0 := by
  rw [← x.tailCutoffProj_coe, polyPartAtInf_tailCutoffProj]

/-- The zeroth partial quotient of any `x : FracIdeal K` vanishes. -/
@[grind =] theorem cfPartialQuot_zero_coe (x : FracIdeal K) :
    cfPartialQuot (x : LaurentSeries K) 0 = 0 := by
  rw [cfPartialQuot_zero, x.polyPartAtInf_coe]

/-- Projection from `LaurentSeries K` onto `FracIdeal K` discarding the polynomial part. -/
def ofLaurent (f : LaurentSeries K) : FracIdeal K :=
  ⟨tailCutoffProj K 1 f, tailCutoffProj_mem_lattice K 1 f⟩

@[simp, grind =] theorem coe_ofLaurent (f : LaurentSeries K) :
    (ofLaurent f : LaurentSeries K) = tailCutoffProj K 1 f := by rfl

@[simp, grind =] theorem ofLaurent_coe (x : FracIdeal K) : ofLaurent (x : LaurentSeries K) = x :=
  ext (coe_ofLaurent (x : LaurentSeries K) |>.trans x.tailCutoffProj_coe)

variable (K) in
/-- Tautological $K$-linear equivalence between `FracIdeal K` and `lattice K K 1`. -/
def equivLattice : FracIdeal K ≃ₗ[K] ↥(TauCeti.LaurentSeries.lattice K K 1) :=
  LinearEquiv.refl K ↥(TauCeti.LaurentSeries.lattice K K 1)

@[simp, grind =] theorem equivLattice_apply (x : FracIdeal K) :
    equivLattice K x = ⟨(x : LaurentSeries K), x.coe_mem_lattice⟩ := by rfl

@[simp, grind =] theorem equivLattice_symm_apply (y : ↥(TauCeti.LaurentSeries.lattice K K 1)) :
    (equivLattice K).symm y = ofLaurent (y : LaurentSeries K) := by
  apply ext; rw [coe_ofLaurent]; exact (tailCutoffProj_coe ⟨y.val, y.property⟩).symm

variable (K) in
/-- Tautological homeomorphism between `FracIdeal K` and `lattice K K 1`. -/
def homeomorphLattice : FracIdeal K ≃ₜ ↥(TauCeti.LaurentSeries.lattice K K 1) :=
  Homeomorph.refl ↥(TauCeti.LaurentSeries.lattice K K 1)

@[simp, grind =] theorem homeomorphLattice_apply (x : FracIdeal K) :
    homeomorphLattice K x = ⟨(x : LaurentSeries K), x.coe_mem_lattice⟩ := by rfl

@[simp, grind =] theorem homeomorphLattice_symm_apply
    (y : ↥(TauCeti.LaurentSeries.lattice K K 1)) :
    (homeomorphLattice K).symm y = ofLaurent (y : LaurentSeries K) := by
  exact equivLattice_symm_apply y

/-- The coercion `FracIdeal K → LaurentSeries K` is continuous. -/
theorem continuous_coe : Continuous (FracIdeal.val (K := K)) := by exact continuous_subtypeVal

/-- The `(j + 1)`-st Laurent coefficient (`[z^{-(j+1)}] x`) of `x : FracIdeal K`. -/
def coeffNat (x : FracIdeal K) (j : ℕ) : K := (x : LaurentSeries K).coeff ((j : ℤ) + 1)

lemma coeffNat_def (x : FracIdeal K) (j : ℕ) :
    x.coeffNat j = (x : LaurentSeries K).coeff ((j : ℤ) + 1) := by rfl

@[simp, grind =] theorem coeffNat_zero (j : ℕ) : (0 : FracIdeal K).coeffNat j = 0 := by
  simp [coeffNat_def]

@[simp, grind =] theorem coeffNat_add (x y : FracIdeal K) (j : ℕ) :
    (x + y).coeffNat j = x.coeffNat j + y.coeffNat j := by simp [coeffNat_def]

@[simp, grind =] theorem coeffNat_neg (x : FracIdeal K) (j : ℕ) :
    (-x).coeffNat j = -x.coeffNat j := by simp [coeffNat_def]

@[simp, grind =] theorem coeffNat_sub (x y : FracIdeal K) (j : ℕ) :
    (x - y).coeffNat j = x.coeffNat j - y.coeffNat j := by simp [coeffNat_def]

@[simp, grind =] theorem coeffNat_smul (c : K) (x : FracIdeal K) (j : ℕ) :
    (c • x).coeffNat j = c * x.coeffNat j := by simp [coeffNat_def]

@[simp, grind =] theorem coeffNat_ofLaurent (f : LaurentSeries K) (j : ℕ) :
    (ofLaurent f).coeffNat j = f.coeff ((j : ℤ) + 1) := by
  rw [coeffNat_def, coe_ofLaurent, coeff_tailCutoffProj_of_le (by omega)]

/-- Two elements of `FracIdeal K` are equal iff all of their `coeffNat` coordinates agree. -/
theorem ext_coeffNat {x y : FracIdeal K} (h : ∀ j : ℕ, x.coeffNat j = y.coeffNat j) : x = y := by
  apply ext; ext k
  by_cases hk : k < 1
  · rw [x.coeff_coe_of_lt_one hk, y.coeff_coe_of_lt_one hk]
  · rw [show k = (((k - 1).toNat : ℕ) : ℤ) + 1 by omega]; exact h (k - 1).toNat

private theorem isPWO_Ici_one : (Set.Ici (1 : ℤ)).IsPWO := by
  rw [show Set.Ici (1 : ℤ) = (fun n : ℕ ↦ (1 : ℤ) + (n : ℤ)) '' Set.univ by
    ext k; simp only [Set.mem_Ici, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun _ ↦ ⟨(k - 1).toNat, by omega⟩, fun ⟨_, _⟩ ↦ by omega⟩]
  exact (Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone fun _ _ _ ↦ by omega

private def ofSeqAux (u : ℕ → K) : FracIdeal K :=
  ⟨{ coeff := fun k ↦ if 1 ≤ k then u (k - 1).toNat else 0
     isPWO_support' := isPWO_Ici_one.mono fun k hk ↦ by
       rw [Function.mem_support] at hk; rw [Set.mem_Ici]
       exact by_contra fun hlt ↦ hk (ite_eq_right_iff.mpr fun hle ↦ (hlt hle).elim) },
   TauCeti.LaurentSeries.mem_lattice_iff.mpr fun _ hk ↦
     ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hk hle).elim⟩

variable (K) in
/-- Canonical $K$-linear isomorphism `FracIdeal K ≃ₗ[K] (ℕ → K)` sending `x` to `x.coeffNat`. -/
def coeffEquiv : FracIdeal K ≃ₗ[K] (ℕ → K) where
  toFun x := x.coeffNat
  map_add' x y := funext (coeffNat_add x y)
  map_smul' c x := funext (coeffNat_smul c x)
  invFun := ofSeqAux
  left_inv x := ext_coeffNat fun j ↦ by
    change (if 1 ≤ (j : ℤ) + 1 then x.coeffNat ((j : ℤ) + 1 - 1).toNat else 0) = x.coeffNat j
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; congr 1; omega
  right_inv u := funext fun j ↦ by
    change (if 1 ≤ (j : ℤ) + 1 then u ((j : ℤ) + 1 - 1).toNat else 0) = u j
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; congr 1; omega

theorem coeffEquiv_eq_coeffNat (x : FracIdeal K) : coeffEquiv K x = x.coeffNat := by rfl

@[simp, grind =] theorem coeffEquiv_apply (x : FracIdeal K) (j : ℕ) :
    coeffEquiv K x j = x.coeffNat j := by rfl

@[simp, grind =] theorem coeffNat_coeffEquiv_symm (u : ℕ → K) (j : ℕ) :
    ((coeffEquiv K).symm u).coeffNat j = u j := congrFun ((coeffEquiv K).apply_symm_apply u) j

@[simp, grind =] theorem coeff_coe_coeffEquiv_symm (u : ℕ → K) (k : ℤ) :
    (((coeffEquiv K).symm u : FracIdeal K) : LaurentSeries K).coeff k =
      if 1 ≤ k then u (k - 1).toNat else 0 := by rfl

/-- Every valuation lattice coset is open in `FracIdeal K`. -/
theorem isOpen_coset_lattice (x₀ : LaurentSeries K) (a : ℤ) :
    IsOpen
      {x : FracIdeal K | (x : LaurentSeries K) - x₀ ∈ TauCeti.LaurentSeries.lattice K K a} := by
  rw [isOpen_iff_mem_nhds]; intro x hx
  have hsub : Continuous fun y : FracIdeal K ↦ (y : LaurentSeries K) - (x : LaurentSeries K) :=
    continuous_coe.sub continuous_const
  have h0 : (TauCeti.LaurentSeries.lattice K K a : Set (LaurentSeries K)) ∈
      nhds ((x : LaurentSeries K) - (x : LaurentSeries K)) := by
    rw [sub_self]
    exact (TauCeti.LaurentSeries.hasBasis_nhds_zero_lattice (K := K)).mem_of_mem (i := a) trivial
  filter_upwards [hsub.continuousAt h0] with y hy
  have hmem := (TauCeti.LaurentSeries.lattice K K a).add_mem hy hx
  rwa [show ((y : LaurentSeries K) - (x : LaurentSeries K)) + ((x : LaurentSeries K) - x₀) =
    (y : LaurentSeries K) - x₀ by ring] at hmem

/-- Every coordinate fiber `{x : FracIdeal K | x.coeffNat j = a}` is open. -/
theorem isOpen_coeffNat_eq (j : ℕ) (a : K) : IsOpen {x : FracIdeal K | x.coeffNat j = a} := by
  rw [isOpen_iff_mem_nhds]; intro x hx
  have hopen := isOpen_coset_lattice (x : LaurentSeries K) ((j : ℤ) + 2)
  filter_upwards [hopen.mem_nhds (by simp [sub_self] : x ∈ _)] with y hy
  have hdiff := TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hy (by omega : (j : ℤ) + 1 < _)
  rw [coeff_sub, sub_eq_zero] at hdiff; exact hdiff.trans hx

/-- Every coordinate fiber `{x : FracIdeal K | x.coeffNat j = a}` is closed. -/
theorem isClosed_coeffNat_eq (j : ℕ) (a : K) : IsClosed {x : FracIdeal K | x.coeffNat j = a} := by
  rw [← isOpen_compl_iff, show {x : FracIdeal K | x.coeffNat j = a}ᶜ =
    ⋃ b ∈ ({b : K | b ≠ a} : Set K), {x : FracIdeal K | x.coeffNat j = b} by ext; simp]
  exact isOpen_biUnion fun b _ ↦ isOpen_coeffNat_eq j b

/-- Every coordinate fiber `{x : FracIdeal K | x.coeffNat j = a}` is Borel measurable. -/
theorem measurableSet_coeffNat_eq (j : ℕ) (a : K) :
    MeasurableSet {x : FracIdeal K | x.coeffNat j = a} := (isOpen_coeffNat_eq j a).measurableSet

/-- Coordinate extraction `x ↦ x.coeffNat j` is continuous into discrete `K`. -/
theorem continuous_coeffNat [TopologicalSpace K] [DiscreteTopology K] (j : ℕ) :
    Continuous (fun x : FracIdeal K ↦ x.coeffNat j) :=
  continuous_discrete_rng.mpr fun a ↦ isOpen_coeffNat_eq j a

/-- Coordinate extraction `x ↦ x.coeffNat j` is Borel measurable into any measurable `K`. -/
theorem measurable_coeffNat [MeasurableSpace K] (j : ℕ) :
    Measurable (fun x : FracIdeal K ↦ x.coeffNat j) := fun s _ ↦ by
  rw [show s = ⋃ a ∈ s, {a} by ext b; simp, Set.preimage_iUnion₂]
  exact (isOpen_biUnion fun a _ ↦ isOpen_coeffNat_eq j a).measurableSet

private def cylSet (N : ℕ) (c : Fin N → K) : Set (FracIdeal K) :=
  {x : FracIdeal K | ∀ j : Fin N, x.coeffNat j.val = c j}

private theorem isOpen_cylSet (N : ℕ) (c : Fin N → K) : IsOpen (cylSet N c) := by
  rw [show cylSet N c = ⋂ j : Fin N, {x : FracIdeal K | x.coeffNat j.val = c j} by
    ext; simp [cylSet]]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_coeffNat_eq j.val (c j)

private theorem exists_cylSet_subset_of_isOpen {U : Set (FracIdeal K)} (hU : IsOpen U)
    {x : FracIdeal K} (hx : x ∈ U) :
    ∃ (N : ℕ) (c : Fin N → K), x ∈ cylSet N c ∧ cylSet N c ⊆ U := by
  rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
  have hxV : (0 : LaurentSeries K) + (x : LaurentSeries K) ∈ V := by rw [zero_add]; exact hx
  have hcont : Continuous (fun g : LaurentSeries K ↦ g + (x : LaurentSeries K)) :=
    continuous_id.add continuous_const
  rcases (TauCeti.LaurentSeries.hasBasis_nhds_zero_lattice (K := K)).mem_iff.mp
      (hcont.continuousAt (hV.mem_nhds hxV)) with ⟨a, -, ha⟩
  refine ⟨(a - 1).toNat, fun j ↦ x.coeffNat j.val, fun _ ↦ rfl, fun y hy ↦ ?_⟩
  have hmem : (y : LaurentSeries K) - (x : LaurentSeries K) ∈
      TauCeti.LaurentSeries.lattice K K a := by
    rw [TauCeti.LaurentSeries.mem_lattice_iff]; intro k hk; rw [coeff_sub]
    by_cases hk1 : k < 1
    · rw [y.coeff_coe_of_lt_one hk1, x.coeff_coe_of_lt_one hk1, sub_self]
    · have hyeq : y.coeffNat (k - 1).toNat = x.coeffNat (k - 1).toNat :=
        hy ⟨(k - 1).toNat, by omega⟩
      rw [coeffNat_def, coeffNat_def] at hyeq
      rw [show k = (((k - 1).toNat : ℕ) : ℤ) + 1 by omega, hyeq, sub_self]
  have hadd : (y : LaurentSeries K) - (x : LaurentSeries K) + (x : LaurentSeries K) ∈ V := ha hmem
  rwa [sub_add_cancel] at hadd

end Field

section FiniteField

variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field $F$, `FracIdeal F` is compact in the valuation topology. -/
instance instCompactSpace : CompactSpace (FracIdeal F) := by
  let tsF : TopologicalSpace F := ⊥
  have _ : DiscreteTopology F := ⟨rfl⟩
  have hcont : Continuous ((coeffEquiv F).symm : (ℕ → F) → FracIdeal F) := by
    rw [continuous_def]; intro U hU; rw [isOpen_iff_mem_nhds]; intro u hu
    rcases exists_cylSet_subset_of_isOpen hU hu with ⟨N, c, huc, hcU⟩
    have hopen : IsOpen {v : ℕ → F | ∀ j : Fin N, v j.val = c j} := by
      rw [show {v : ℕ → F | ∀ j : Fin N, v j.val = c j} =
          ⋂ j : Fin N, (Function.eval j.val) ⁻¹' ({c j} : Set F) by ext; simp]
      exact isOpen_iInter_of_finite fun j ↦
        (isOpen_discrete ({c j} : Set F)).preimage (continuous_apply j.val)
    filter_upwards [hopen.mem_nhds (fun j ↦ by simpa using huc j)] with v hv
    exact hcU fun j ↦ by simpa using hv j
  refine ⟨?_⟩; rw [← (coeffEquiv F).symm.surjective.range_eq]; exact isCompact_range hcont

/-- Over a finite field $F$, `FracIdeal F` is second-countable in the valuation topology. -/
instance instSecondCountableTopology : SecondCountableTopology (FracIdeal F) := by
  have hbasis : TopologicalSpace.IsTopologicalBasis
      (Set.range fun p : (Σ N : ℕ, Fin N → F) ↦ cylSet p.1 p.2) :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨p, rfl⟩; exact isOpen_cylSet p.1 p.2) fun x U hx hU ↦ by
        rcases exists_cylSet_subset_of_isOpen hU hx with ⟨N, c, hxc, hcU⟩
        exact ⟨cylSet N c, ⟨⟨N, c⟩, rfl⟩, hxc, hcU⟩
  exact hbasis.secondCountableTopology (Set.countable_range _)

/-- `(coeffEquiv F).symm` is Borel measurable when `F` has the discrete measurable space. -/
theorem measurable_coeffEquiv_symm [MeasurableSpace F] [DiscreteMeasurableSpace F] :
    Measurable (⇑(coeffEquiv F).symm : (ℕ → F) → FracIdeal F) := by
  refine measurable_generateFrom fun U hU ↦ ?_
  have hU_eq :
      U = ⋃ (p : {p : Σ N : ℕ, Fin N → F // cylSet p.1 p.2 ⊆ U}), cylSet p.val.1 p.val.2 := by
    ext x; simp only [Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hp, hxp⟩ ↦ hp hxp⟩
    rcases exists_cylSet_subset_of_isOpen hU hx with ⟨N, c, hxc, hcU⟩; exact ⟨⟨N, c⟩, hcU, hxc⟩
  rw [hU_eq, Set.preimage_iUnion]
  refine MeasurableSet.iUnion fun p ↦ ?_
  rw [show (coeffEquiv F).symm ⁻¹' cylSet p.val.1 p.val.2 =
      ⋂ j : Fin p.val.1, (Function.eval j.val) ⁻¹' ({p.val.2 j} : Set F) by ext; simp [cylSet]]
  exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j.val) MeasurableSet.of_discrete

variable (F) in
/-- Measurable equivalence `FracIdeal F ≃ᵐ (ℕ → F)` over finite discrete measurable `F`. -/
def measurableEquivSeq [MeasurableSpace F] [DiscreteMeasurableSpace F] :
    FracIdeal F ≃ᵐ (ℕ → F) where
  toEquiv := (coeffEquiv F).toEquiv
  measurable_toFun := measurable_pi_iff.mpr fun j ↦ measurable_coeffNat j
  measurable_invFun := measurable_coeffEquiv_symm

@[simp, grind =] theorem measurableEquivSeq_apply [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (x : FracIdeal F) (j : ℕ) : measurableEquivSeq F x j = x.coeffNat j := by rfl

@[simp, grind =] theorem measurableEquivSeq_symm_apply
    [MeasurableSpace F] [DiscreteMeasurableSpace F] (u : ℕ → F) :
    (measurableEquivSeq F).symm u = (coeffEquiv F).symm u := by rfl

end FiniteField

end FracIdeal

/-! ### 2. Normalized Additive Haar Probability Measure on `FracIdeal F` -/

section HaarMeasureDiscreteAux

variable {F : Type*} [Field F] [Fintype F] [MeasurableSpace F]

private theorem isProbabilityMeasure_uniformUniv [DiscreteMeasurableSpace F] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset F)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := F)))
    (ENNReal.natCast_ne_top _)

variable (F) in
private def haarFracIdealAux : Measure (FracIdeal F) :=
  (Measure.infinitePi fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset F)).map
    (FracIdeal.coeffEquiv F).symm

private theorem isProbabilityMeasure_haarFracIdealAux [DiscreteMeasurableSpace F] :
    IsProbabilityMeasure (haarFracIdealAux F) := by
  have _ := isProbabilityMeasure_uniformUniv (F := F)
  refine ⟨?_⟩
  rw [haarFracIdealAux, Measure.map_apply FracIdeal.measurable_coeffEquiv_symm MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private theorem haarFracIdealAux_cylinder [DiscreteMeasurableSpace F] (N : ℕ) (c : Fin N → F) :
    haarFracIdealAux F {x : FracIdeal F | ∀ j : Fin N, x.coeffNat j.val = c j} =
      ((Fintype.card F : ℝ≥0∞) ^ N)⁻¹ := by
  have _ := isProbabilityMeasure_uniformUniv (F := F)
  have hmeas : MeasurableSet {x : FracIdeal F | ∀ j : Fin N, x.coeffNat j.val = c j} :=
    (FracIdeal.isOpen_cylSet N c).measurableSet
  rw [haarFracIdealAux, Measure.map_apply FracIdeal.measurable_coeffEquiv_symm hmeas]
  let t : ℕ → Set F := fun i ↦ if h : i < N then {c ⟨i, h⟩} else Set.univ
  have hpre : (FracIdeal.coeffEquiv F).symm ⁻¹'
      {x : FracIdeal F | ∀ j : Fin N, x.coeffNat j.val = c j} = Set.pi (Finset.range N) t := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, FracIdeal.coeffNat_coeffEquiv_symm,
      Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    refine ⟨fun hu i hi ↦ ?_, fun hu j ↦ ?_⟩
    · simp only [t, hi, ↓reduceDIte, Set.mem_singleton_iff]; exact hu ⟨i, hi⟩
    · simpa only [t, j.isLt, ↓reduceDIte, Set.mem_singleton_iff] using hu j.val j.isLt
  rw [hpre, Measure.infinitePi_pi
    (μ := fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset F))
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hprod : (∏ i ∈ Finset.range N, Measure.uniformOfFinset (Finset.univ : Finset F) (t i)) =
      ∏ _ ∈ Finset.range N, (Fintype.card F : ℝ≥0∞)⁻¹ :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hlt := Finset.mem_range.mp hi
      rw [show t i = {c ⟨i, hlt⟩} by simp [t, hlt],
        Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [hprod, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]

private theorem map_add_uniformUniv [DiscreteMeasurableSpace F] (a : F) :
    (Measure.uniformOfFinset (Finset.univ : Finset F)).map (a + ·) =
      Measure.uniformOfFinset (Finset.univ : Finset F) := by
  ext s _
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
  congr 2
  refine Finset.card_bij (fun x _ ↦ a + x) (fun _ hx ↦ by simpa using hx)
    (fun _ _ _ _ h ↦ add_left_cancel h) fun y hy ↦ ⟨-a + y, by simpa using hy, by abel⟩

private theorem isAddLeftInvariant_haarFracIdealAux [DiscreteMeasurableSpace F] :
    Measure.IsAddLeftInvariant (haarFracIdealAux F) := by
  have _ := isProbabilityMeasure_uniformUniv (F := F)
  have hm := FracIdeal.measurable_coeffEquiv_symm (F := F)
  refine ⟨fun g ↦ ?_⟩
  have hadd : Continuous (fun x : FracIdeal F ↦ g + x) := continuous_const.add continuous_id
  rw [haarFracIdealAux, Measure.map_map hadd.measurable hm]
  have hcomp : (fun x : FracIdeal F ↦ g + x) ∘ (FracIdeal.coeffEquiv F).symm =
      (FracIdeal.coeffEquiv F).symm ∘ (fun u i ↦ FracIdeal.coeffEquiv F g i + u i) := by
    ext1 u
    change g + (FracIdeal.coeffEquiv F).symm u =
      (FracIdeal.coeffEquiv F).symm (FracIdeal.coeffEquiv F g + u)
    rw [map_add, LinearEquiv.symm_apply_apply]
  have hm_shift : Measurable (fun (u : ℕ → F) (i : ℕ) ↦ FracIdeal.coeffEquiv F g i + u i) :=
    measurable_pi_iff.mpr fun i ↦ Measurable.of_discrete.comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map hm hm_shift,
    Measure.infinitePi_map_pi _ (fun _ ↦ Measurable.of_discrete)]
  simp_rw [map_add_uniformUniv]

end HaarMeasureDiscreteAux

section HaarMeasure

variable {F : Type*} [Field F] [Fintype F]

variable (F) in
/-- Normalized additive Haar probability measure on `FracIdeal F` over a finite field $F$,
defined by pushing forward the countable uniform product measure on $F^{\mathbb{N}}$ along
`(FracIdeal.coeffEquiv F).symm`. -/
def haarFracIdeal : Measure (FracIdeal F) := @haarFracIdealAux F _ _ ⊤

omit [Field F] [Fintype F] in
private theorem discreteMeasurableSpace_top : @DiscreteMeasurableSpace F ⊤ :=
  @DiscreteMeasurableSpace.mk F ⊤ fun _ ↦ trivial

private theorem haarFracIdeal_eq_aux [mF : MeasurableSpace F] [DiscreteMeasurableSpace F] :
    haarFracIdeal F = haarFracIdealAux F := by
  have hmF : mF = ⊤ :=
    MeasurableSpace.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ MeasurableSet.of_discrete⟩
  subst hmF; rfl

/-- `haarFracIdeal F` is a probability measure on `FracIdeal F`. -/
instance instIsProbabilityMeasureHaarFracIdeal : IsProbabilityMeasure (haarFracIdeal F) :=
  @isProbabilityMeasure_haarFracIdealAux F _ _ ⊤ discreteMeasurableSpace_top

/-- Exact `haarFracIdeal` measure of any finite coordinate cylinder in `FracIdeal F`. -/
theorem haarFracIdeal_cylinder (N : ℕ) (c : Fin N → F) :
    haarFracIdeal F {x : FracIdeal F | ∀ j : Fin N, x.coeffNat j.val = c j} =
      ((Fintype.card F : ℝ≥0∞) ^ N)⁻¹ :=
  @haarFracIdealAux_cylinder F _ _ ⊤ discreteMeasurableSpace_top N c

/-- Real-valued `haarFracIdeal` measure of any finite coordinate cylinder in `FracIdeal F`. -/
theorem haarFracIdeal_real_cylinder (N : ℕ) (c : Fin N → F) :
    (haarFracIdeal F).real {x : FracIdeal F | ∀ j : Fin N, x.coeffNat j.val = c j} =
      ((Fintype.card F : ℝ) ^ N)⁻¹ := by
  rw [Measure.real_def, haarFracIdeal_cylinder, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]

/-- Exact `haarFracIdeal` measure of a valuation lattice coset centered at any
`x₀ ∈ TauCeti.LaurentSeries.lattice F F 1`. -/
theorem haarFracIdeal_coset_lattice {x₀ : LaurentSeries F}
    (hx₀ : x₀ ∈ TauCeti.LaurentSeries.lattice F F 1) (N : ℕ) :
    haarFracIdeal F
        {x : FracIdeal F |
          (x : LaurentSeries F) - x₀ ∈ TauCeti.LaurentSeries.lattice F F ((N : ℤ) + 1)} =
      ((Fintype.card F : ℝ≥0∞) ^ N)⁻¹ := by
  have heq : {x : FracIdeal F |
      (x : LaurentSeries F) - x₀ ∈ TauCeti.LaurentSeries.lattice F F ((N : ℤ) + 1)} =
      {x : FracIdeal F | ∀ j : Fin N, x.coeffNat j.val = x₀.coeff ((j.val : ℤ) + 1)} := by
    ext x
    simp only [TauCeti.LaurentSeries.mem_lattice_iff, Set.mem_ofPred_eq, coeff_sub, sub_eq_zero,
      FracIdeal.coeffNat_def]
    refine ⟨fun h j ↦ h ((j.val : ℤ) + 1) (by omega), fun h k hk ↦ ?_⟩
    by_cases hk1 : k < 1
    · rw [x.coeff_coe_of_lt_one hk1, TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hx₀ hk1]
    · have h' := h ⟨(k - 1).toNat, by omega⟩; dsimp only at h'
      rwa [show (((k - 1).toNat : ℕ) : ℤ) + 1 = k by omega] at h'
  rw [heq, haarFracIdeal_cylinder]

/-- Exact `haarFracIdeal` measure of a valuation lattice coset centered at `x₀ : FracIdeal F`. -/
theorem haarFracIdeal_coset_coe (x₀ : FracIdeal F) (N : ℕ) :
    haarFracIdeal F
        {x : FracIdeal F |
          (x : LaurentSeries F) - (x₀ : LaurentSeries F) ∈
            TauCeti.LaurentSeries.lattice F F ((N : ℤ) + 1)} =
      ((Fintype.card F : ℝ≥0∞) ^ N)⁻¹ :=
  haarFracIdeal_coset_lattice x₀.coe_mem_lattice N

/-- `haarFracIdeal F` is a left-invariant additive Haar probability measure on `FracIdeal F`. -/
instance instIsAddHaarMeasureHaarFracIdeal : (haarFracIdeal F).IsAddHaarMeasure := by
  have _ : Measure.IsAddLeftInvariant (haarFracIdeal F) :=
    @isAddLeftInvariant_haarFracIdealAux F _ _ ⊤ discreteMeasurableSpace_top
  have _ : Measure.IsOpenPosMeasure (haarFracIdeal F) := by
    refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
    rcases FracIdeal.exists_cylSet_subset_of_isOpen hU hx with ⟨N, c, -, hcU⟩
    have hpos : haarFracIdeal F (FracIdeal.cylSet N c) ≠ 0 := by
      rw [FracIdeal.cylSet, haarFracIdeal_cylinder, ENNReal.inv_ne_zero]
      exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    exact ne_of_gt ((pos_iff_ne_zero.mpr hpos).trans_le (measure_mono hcU))
  exact {}

/-- Uniqueness of the normalized additive Haar probability measure on `FracIdeal F`. -/
theorem eq_haarFracIdeal_of_isAddHaarMeasure (μ : Measure (FracIdeal F))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] : μ = haarFracIdeal F :=
  Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure μ (haarFracIdeal F)

/-- Under `haarFracIdeal F`, each coordinate `x ↦ x.coeffNat j` is uniform on `F`. -/
theorem hasLaw_coeffNat_haarFracIdeal [MeasurableSpace F] [DiscreteMeasurableSpace F] (j : ℕ) :
    HasLaw (fun x : FracIdeal F ↦ x.coeffNat j)
      (Measure.uniformOfFinset (Finset.univ : Finset F)) (haarFracIdeal F) := by
  have _ := isProbabilityMeasure_uniformUniv (F := F)
  have hm := FracIdeal.measurable_coeffNat (K := F) j
  refine ⟨hm.aemeasurable, ?_⟩
  rw [haarFracIdeal_eq_aux, haarFracIdealAux,
    Measure.map_map hm FracIdeal.measurable_coeffEquiv_symm,
    show (fun x : FracIdeal F ↦ x.coeffNat j) ∘ (FracIdeal.coeffEquiv F).symm = Function.eval j by
      ext u; simp, Measure.infinitePi_map_eval]

/-- Under `haarFracIdeal F`, the coordinates `(fun x ↦ x.coeffNat j)_{j : ℕ}` are independent. -/
theorem iIndepFun_coeffNat_haarFracIdeal [MeasurableSpace F] [DiscreteMeasurableSpace F] :
    iIndepFun (fun (j : ℕ) (x : FracIdeal F) ↦ x.coeffNat j) (haarFracIdeal F) := by
  have _ := isProbabilityMeasure_uniformUniv (F := F)
  have hm := measurable_pi_iff.mpr (FracIdeal.measurable_coeffNat (K := F))
  rw [iIndepFun_iff_hasLaw_Pi_infinitePi hasLaw_coeffNat_haarFracIdeal hm.aemeasurable]
  refine ⟨hm.aemeasurable, ?_⟩
  rw [haarFracIdeal_eq_aux, haarFracIdealAux,
    Measure.map_map hm FracIdeal.measurable_coeffEquiv_symm,
    show (fun (x : FracIdeal F) (j : ℕ) ↦ x.coeffNat j) ∘ (FracIdeal.coeffEquiv F).symm = id by
      ext u j; simp, Measure.map_id]

/-- Every singleton in `FracIdeal F` has `haarFracIdeal`-measure zero. -/
theorem haarFracIdeal_singleton (x : FracIdeal F) : haarFracIdeal F {x} = 0 := by
  have hr_lt : (Fintype.card F : ℝ≥0∞)⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hle : ∀ N : ℕ, haarFracIdeal F {x} ≤ ((Fintype.card F : ℝ≥0∞)⁻¹) ^ N := fun N ↦ by
    rw [← ENNReal.inv_pow, ← haarFracIdeal_coset_coe x N]
    refine measure_mono fun y hy ↦ ?_
    change (y : LaurentSeries F) - (x : LaurentSeries F) ∈
      TauCeti.LaurentSeries.lattice F F ((N : ℤ) + 1)
    rw [Set.mem_singleton_iff.mp hy, sub_self]
    exact (TauCeti.LaurentSeries.lattice F F ((N : ℤ) + 1)).zero_mem
  exact nonpos_iff_eq_zero.mp
    (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt)
      (Filter.Eventually.of_forall hle))

/-- `haarFracIdeal F` assigns measure zero to every singleton. -/
instance instNullSingletonClassHaarFracIdeal : NullSingletonClass (haarFracIdeal F) :=
  ⟨haarFracIdeal_singleton⟩

omit [Fintype F] in
private theorem coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial F) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

omit [Fintype F] in
private theorem countable_polynomial [Finite F] : Countable (Polynomial F) := by
  let e : (Σ d : ℕ, Fin (d + 1) → F) → Polynomial F :=
    fun p ↦ ∑ i : Fin (p.1 + 1), Polynomial.monomial i.val (p.2 i)
  refine Function.Surjective.countable (f := e) fun P ↦ ⟨⟨P.natDegree, fun i ↦ P.coeff i.val⟩, ?_⟩
  ext n; simp only [e, coeff_finset_sum_poly, Polynomial.coeff_monomial_apply]
  by_cases hn : n ≤ P.natDegree
  · rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_of_le hn⟩]
    · simp
    · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ (hb (Fin.ext h.symm)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hn)]
    exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega

omit [Fintype F] in
private theorem countable_rat_in_fracIdeal [Finite F] :
    {x : FracIdeal F | (x : LaurentSeries F) ∈ Set.range (ratFuncAtInf (K := F))}.Countable := by
  have _ : Countable (Polynomial F) := countable_polynomial
  let g : Polynomial F × Polynomial F → RatFunc F :=
    fun p ↦ algebraMap (Polynomial F) (RatFunc F) p.1 / algebraMap (Polynomial F) (RatFunc F) p.2
  have _ : Countable (RatFunc F) :=
    Function.Surjective.countable (f := g) fun r ↦ ⟨(r.num, r.denom), RatFunc.num_div_denom r⟩
  exact (Set.countable_range _).preimage FracIdeal.coe_injective

/-- The subset of rational series in `FracIdeal F` has `haarFracIdeal`-measure zero. -/
theorem haarFracIdeal_mem_range_ratFuncAtInf_eq_zero :
    haarFracIdeal F
      {x : FracIdeal F | (x : LaurentSeries F) ∈ Set.range (ratFuncAtInf (K := F))} = 0 :=
  countable_rat_in_fracIdeal.measure_zero (haarFracIdeal F)

/-- Almost every element of `FracIdeal F` with respect to `haarFracIdeal F` is irrational. -/
theorem ae_not_mem_range_ratFuncAtInf :
    ∀ᵐ (x : FracIdeal F) ∂(haarFracIdeal F),
      (x : LaurentSeries F) ∉ Set.range (ratFuncAtInf (K := F)) :=
  measure_mono_null (fun (_ : FracIdeal F) hx ↦ Classical.not_not.mp hx)
    haarFracIdeal_mem_range_ratFuncAtInf_eq_zero

end HaarMeasure

/-! ### 3. Berthé–Nakada Continued-Fraction Cylinder Law and Khinchin's Strong Law -/

private theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ i ∈ Finset.range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private theorem sum_Icc_one_eq_sum_fin {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ i : Fin m, f (i.val + 1) := by
  rw [sum_Icc_one_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1))]

section CylinderAlgebraic

variable {K : Type*} [Field K]

/-- Continued-fraction cylinder of depth `m` in `FracIdeal K` prescribed by `B 1, ..., B m`. -/
def cfCylinder (m : ℕ) (B : ℕ → Polynomial K) : Set (FracIdeal K) :=
  {x : FracIdeal K | ∀ k ∈ Finset.Icc 1 m, cfPartialQuot (x : LaurentSeries K) k = B k}

lemma cfCylinder_def (m : ℕ) (B : ℕ → Polynomial K) :
    cfCylinder m B =
      {x : FracIdeal K | ∀ k ∈ Finset.Icc 1 m, cfPartialQuot (x : LaurentSeries K) k = B k} := by
  rfl

@[simp, grind =] theorem mem_cfCylinder {m : ℕ} {B : ℕ → Polynomial K} {x : FracIdeal K} :
    x ∈ cfCylinder m B ↔
      ∀ k ∈ Finset.Icc 1 m, cfPartialQuot (x : LaurentSeries K) k = B k := by rfl

@[simp, grind =] theorem cfCylinder_zero (B : ℕ → Polynomial K) : cfCylinder 0 B = Set.univ := by
  ext x; simp

private theorem cfMat_congr {a b : ℕ → Polynomial K} {m : ℕ} (h : ∀ k ≤ m, a k = b k) :
    cfMat a m = cfMat b m := by
  induction m with
  | zero => rw [cfMat_zero, cfMat_zero, h 0 le_rfl]
  | succ m ih =>
    rw [cfMat_succ, cfMat_succ, ih fun k hk ↦ h k (Nat.le_succ_of_le hk), h (m + 1) le_rfl]

private theorem cfDen_ne_zero_of_Icc {a : ℕ → Polynomial K} {m : ℕ}
    (ha : ∀ k ∈ Finset.Icc 1 m, 1 ≤ (a k).natDegree) : cfDen a m ≠ 0 := by
  let a' : ℕ → Polynomial K := fun k ↦ if k ≤ m then a k else Polynomial.X
  have ha' : ∀ k ≥ 1, 1 ≤ (a' k).natDegree := fun k hk ↦ by
    dsimp only [a']; split_ifs with hle
    · exact ha k (Finset.mem_Icc.mpr ⟨hk, hle⟩)
    · rw [Polynomial.natDegree_X]
  rw [cfDen_def, cfMat_congr (a := a) (b := a') (fun k hk ↦ by simp [a', hk]), ← cfDen_def]
  exact cfDen_ne_zero ha' m

private theorem order_polyAtInf_add_of_mem_lattice {P : Polynomial K} (hP : 1 ≤ P.natDegree)
    {y : LaurentSeries K} (hy : y ∈ TauCeti.LaurentSeries.lattice K K 1) :
    polyAtInf P + y ≠ 0 ∧ (polyAtInf P + y).order = -(P.natDegree : ℤ) := by
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP; omega
  have hc_lead : (polyAtInf P + y).coeff (-(P.natDegree : ℤ)) ≠ 0 := by
    rw [coeff_add, coeff_polyAtInf_neg,
      TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hy (by omega), add_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hne : polyAtInf P + y ≠ 0 := fun h0 ↦ hc_lead (by rw [h0, coeff_zero])
  have htop : (polyAtInf P + y).orderTop = (-(P.natDegree : ℤ) : ℤ) :=
    HahnSeries.orderTop_eq_of_le ((HahnSeries.mem_support _ _).mpr hc_lead) fun k hk ↦ by
      by_contra hlt
      exact (HahnSeries.mem_support _ _).mp hk (by
        rw [coeff_add, coeff_polyAtInf, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hy (by omega), add_zero])
  exact ⟨hne, WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans htop)⟩

private theorem mem_lattice_of_order {u : LaurentSeries K} {a : ℤ} (hord : u.order = a) :
    u ∈ TauCeti.LaurentSeries.lattice K K a :=
  TauCeti.LaurentSeries.mem_lattice_iff.mpr fun _ _ ↦
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)

private theorem order_inv_eq {u : LaurentSeries K} (hu : u ≠ 0) : u⁻¹.order = -u.order := by
  have hmul := HahnSeries.order_mul_of_ne_zero
    (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hu)
      (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hu)))
  rw [mul_inv_cancel₀ hu, HahnSeries.order_one] at hmul; omega

private theorem cfPartialQuot_one_eq_iff (x : FracIdeal K) {P : Polynomial K}
    (hP : 1 ≤ P.natDegree) :
    cfPartialQuot (x : LaurentSeries K) 1 = P ↔
      (x : LaurentSeries K) ≠ 0 ∧
        (x : LaurentSeries K)⁻¹ - polyAtInf P ∈ TauCeti.LaurentSeries.lattice K K 1 := by
  have hrem0 : cfRem (x : LaurentSeries K) 0 = (x : LaurentSeries K) := by
    rw [cfRem_zero, x.tailCutoffProj_coe]
  refine ⟨fun h ↦ ?_, fun ⟨_, hy⟩ ↦ ?_⟩
  · rw [cfPartialQuot_succ, hrem0] at h
    have hx0 : (x : LaurentSeries K) ≠ 0 := fun h0 ↦ by
      rw [h0, inv_zero, polyPartAtInf_zero] at h
      rw [← h, Polynomial.natDegree_zero] at hP; omega
    have hrem1 : cfRem (x : LaurentSeries K) 1 = (x : LaurentSeries K)⁻¹ - polyAtInf P := by
      rw [cfRem_succ_eq_sub_polyAtInf, hrem0, h]
    rw [← hrem1, cfRem_succ]; exact ⟨hx0, tailCutoffProj_mem_lattice K 1 _⟩
  · have hpy : polyPartAtInf ((x : LaurentSeries K)⁻¹ - polyAtInf P) = 0 :=
      FracIdeal.polyPartAtInf_coe ⟨_, hy⟩
    rw [cfPartialQuot_succ, hrem0,
      show (x : LaurentSeries K)⁻¹ =
        polyAtInf P + ((x : LaurentSeries K)⁻¹ - polyAtInf P) by ring,
      polyPartAtInf_add, polyPartAtInf_polyAtInf, hpy, add_zero]

private theorem cfRem_ofLaurent_cfRem_one (x : FracIdeal K) (j : ℕ) :
    cfRem (FracIdeal.ofLaurent (cfRem (x : LaurentSeries K) 1) : LaurentSeries K) j =
      cfRem (x : LaurentSeries K) (j + 1) := by
  induction j with
  | zero =>
    rw [cfRem_zero, FracIdeal.coe_ofLaurent, cfRem_succ, tailCutoffProj_tailCutoffProj,
      tailCutoffProj_tailCutoffProj]
  | succ j ih => rw [cfRem_succ, ih, ← cfRem_succ]

private theorem cfPartialQuot_ofLaurent_cfRem_one (x : FracIdeal K) {k : ℕ} (hk : 1 ≤ k) :
    cfPartialQuot (FracIdeal.ofLaurent (cfRem (x : LaurentSeries K) 1) : LaurentSeries K) k =
      cfPartialQuot (x : LaurentSeries K) (k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [cfPartialQuot_succ, cfPartialQuot_succ, cfRem_ofLaurent_cfRem_one]

private theorem cfConv_succ_of_zero {B : ℕ → Polynomial K} (hB0 : B 0 = 0) {m : ℕ}
    (hB : ∀ k ∈ Finset.Icc 1 (m + 1), 1 ≤ (B k).natDegree) :
    cfConv B (m + 1) =
      (polyAtInf (B 1) + cfConv (fun k ↦ if k = 0 then 0 else B (k + 1)) m)⁻¹ := by
  let S : ℕ → Polynomial K := fun k ↦ B (k + 1)
  let B' : ℕ → Polynomial K := fun k ↦ if k = 0 then 0 else B (k + 1)
  have hshift : (fun k ↦ S (k + 1)) = (fun k ↦ B' (k + 1)) := by ext k; simp [S, B']
  have hS_conv : cfConv S m = polyAtInf (B 1) + cfConv B' m := by
    cases m with
    | zero => simp [S, B']
    | succ n =>
      have hden_eq : cfDen S (n + 1) = cfDen B' (n + 1) := by
        rw [cfDen_shift, cfDen_shift, hshift]
      have hnum_eq : cfNum S (n + 1) = B 1 * cfDen B' (n + 1) + cfNum B' (n + 1) := by
        rw [cfNum_shift, hshift, ← cfDen_shift, cfNum_shift (a := B') n]
        have hS0 : S 0 = B 1 := rfl; have hB'0 : B' 0 = 0 := rfl
        rw [hS0, hB'0, zero_mul, zero_add]
      have hB'_deg : ∀ k ∈ Finset.Icc 1 (n + 1), 1 ≤ (B' k).natDegree := fun k hk ↦ by
        have h1 := Finset.mem_Icc.mp hk
        simp only [B', show k ≠ 0 by omega, ↓reduceIte]
        exact hB (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hden_ne : polyAtInf (cfDen B' (n + 1)) ≠ 0 :=
        mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero_of_Icc hB'_deg)
      rw [cfConv_def, cfConv_def, hden_eq, hnum_eq, map_add, map_mul, add_div,
        mul_div_cancel_right₀ _ hden_ne]
  rw [cfConv_def, cfNum_shift, hB0, zero_mul, zero_add, cfDen_shift, ← inv_div, ← cfConv_def,
    hS_conv]

private theorem inv_step_lattice_iff {P : Polynomial K} (hP : 1 ≤ P.natDegree)
    {c : LaurentSeries K} (hc : c ∈ TauCeti.LaurentSeries.lattice K K 1) {L : ℤ} (hL : 1 ≤ L)
    (x : FracIdeal K) :
    ((x : LaurentSeries K) ≠ 0 ∧
      (x : LaurentSeries K)⁻¹ - polyAtInf P ∈ TauCeti.LaurentSeries.lattice K K 1 ∧
      ((x : LaurentSeries K)⁻¹ - polyAtInf P) - c ∈ TauCeti.LaurentSeries.lattice K K L) ↔
      (x : LaurentSeries K) - (polyAtInf P + c)⁻¹ ∈
        TauCeti.LaurentSeries.lattice K K (2 * (P.natDegree : ℤ) + L) := by
  set d : ℤ := (P.natDegree : ℤ)
  rcases order_polyAtInf_add_of_mem_lattice hP hc with ⟨hbc_ne, hbc_ord⟩
  have hbc_mem : polyAtInf P + c ∈ TauCeti.LaurentSeries.lattice K K (-d) :=
    mem_lattice_of_order hbc_ord
  have hbcinv_ord : ((polyAtInf P + c)⁻¹).order = d := by
    rw [order_inv_eq hbc_ne, hbc_ord, neg_neg]
  have hbcinv_mem : (polyAtInf P + c)⁻¹ ∈ TauCeti.LaurentSeries.lattice K K d :=
    mem_lattice_of_order hbcinv_ord
  refine ⟨fun ⟨_, hy1, hyc⟩ ↦ ?_, fun hdiff ↦ ?_⟩
  · set y : LaurentSeries K := (x : LaurentSeries K)⁻¹ - polyAtInf P
    rcases order_polyAtInf_add_of_mem_lattice hP hy1 with ⟨hby_ne, hby_ord⟩
    have hmul2 := TauCeti.LaurentSeries.mul_mem_lattice
      (TauCeti.LaurentSeries.mul_mem_lattice
        ((TauCeti.LaurentSeries.lattice K K L).neg_mem hyc)
        (mem_lattice_of_order (by rw [order_inv_eq hby_ne, hby_ord, neg_neg]))) hbcinv_mem
    rw [show (x : LaurentSeries K) = (polyAtInf P + y)⁻¹ by
        rw [show polyAtInf P + y = (x : LaurentSeries K)⁻¹ by simp [y], inv_inv],
      show (polyAtInf P + y)⁻¹ - (polyAtInf P + c)⁻¹ =
        -(y - c) * (polyAtInf P + y)⁻¹ * (polyAtInf P + c)⁻¹ by field_simp [hby_ne, hbc_ne]; ring]
    rwa [show L + d + d = 2 * d + L by omega] at hmul2
  · have hx_coeff_d : (x : LaurentSeries K).coeff d ≠ 0 := by
      have h0 := TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hdiff (by omega : d < _)
      rw [coeff_sub, sub_eq_zero] at h0
      rw [h0, ← hbcinv_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr (inv_ne_zero hbc_ne)
    have hx0 : (x : LaurentSeries K) ≠ 0 := fun h0 ↦ hx_coeff_d (by rw [h0, coeff_zero])
    have hx_mem_d : (x : LaurentSeries K) ∈ TauCeti.LaurentSeries.lattice K K d :=
      TauCeti.LaurentSeries.mem_lattice_iff.mpr fun k hk ↦ by
        have h0 := TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hdiff (by omega : k < _)
        rwa [coeff_sub, TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hbcinv_mem hk,
          sub_zero] at h0
    have hx_ord : (x : LaurentSeries K).order = d :=
      WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hx0).trans
        (HahnSeries.orderTop_eq_of_le ((HahnSeries.mem_support _ _).mpr hx_coeff_d) fun k hk ↦ by
          by_contra hlt
          exact (HahnSeries.mem_support _ _).mp hk
            (TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hx_mem_d (not_le.mp hlt))))
    have hmul2 := TauCeti.LaurentSeries.mul_mem_lattice
      (TauCeti.LaurentSeries.mul_mem_lattice
        ((TauCeti.LaurentSeries.lattice K K (2 * d + L)).neg_mem hdiff)
        (mem_lattice_of_order (by rw [order_inv_eq hx0, hx_ord]))) hbc_mem
    rw [show 2 * d + L + -d + -d = L by omega] at hmul2
    have hyc : ((x : LaurentSeries K)⁻¹ - polyAtInf P) - c ∈
        TauCeti.LaurentSeries.lattice K K L := by
      rwa [show ((x : LaurentSeries K)⁻¹ - polyAtInf P) - c =
        -((x : LaurentSeries K) - (polyAtInf P + c)⁻¹) *
          (x : LaurentSeries K)⁻¹ * (polyAtInf P + c) by field_simp [hx0, hbc_ne]; ring]
    have hsum := (TauCeti.LaurentSeries.lattice K K 1).add_mem
      (TauCeti.LaurentSeries.lattice_antitone hL hyc) hc
    rw [sub_add_cancel] at hsum; exact ⟨hx0, hsum, hyc⟩

/-- When `B 0 = 0` and `1 ≤ deg(B k)` for `1 ≤ k ≤ m`, `cfConv B m` lies in `lattice K K 1`. -/
theorem cfConv_mem_lattice_one {m : ℕ} {B : ℕ → Polynomial K} (hB0 : B 0 = 0)
    (hB : ∀ k ∈ Finset.Icc 1 m, 1 ≤ (B k).natDegree) :
    cfConv B m ∈ TauCeti.LaurentSeries.lattice K K 1 := by
  induction m generalizing B with
  | zero =>
    rw [cfConv_zero, hB0, map_zero]; exact (TauCeti.LaurentSeries.lattice K K 1).zero_mem
  | succ m ih =>
    let B' : ℕ → Polynomial K := fun k ↦ if k = 0 then 0 else B (k + 1)
    have hB' : ∀ k ∈ Finset.Icc 1 m, 1 ≤ (B' k).natDegree := fun k hk ↦ by
      have h1 := Finset.mem_Icc.mp hk
      simp only [B', show k ≠ 0 by omega, ↓reduceIte]
      exact hB (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hB1 : 1 ≤ (B 1).natDegree := hB 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rcases order_polyAtInf_add_of_mem_lattice hB1 (ih rfl hB') with ⟨hne, hord⟩
    rw [cfConv_succ_of_zero hB0 hB]
    exact TauCeti.LaurentSeries.lattice_antitone (Int.ofNat_le.mpr hB1)
      (mem_lattice_of_order (by rw [order_inv_eq hne, hord, neg_neg]))

/-- Exact algebraic coset characterization of continued-fraction cylinders over any field $K$:
when $B_0 = 0$ and $\deg B_k \ge 1$ for $1 \le k \le m$, `cfCylinder m B` equals the coset of
`TauCeti.LaurentSeries.lattice K K (2 * D + 1)` centered at `cfConv B m`. -/
theorem cfCylinder_eq_coset_lattice (m : ℕ) {B : ℕ → Polynomial K} (hB0 : B 0 = 0)
    (hB : ∀ k ∈ Finset.Icc 1 m, 1 ≤ (B k).natDegree) :
    cfCylinder m B =
      {x : FracIdeal K |
        (x : LaurentSeries K) - cfConv B m ∈
          TauCeti.LaurentSeries.lattice K K
            (2 * ((∑ k ∈ Finset.Icc 1 m, (B k).natDegree : ℕ) : ℤ) + 1)} := by
  induction m generalizing B with
  | zero => ext x; simp [hB0, x.coe_mem_lattice]
  | succ m ih =>
    let B' : ℕ → Polynomial K := fun k ↦ if k = 0 then 0 else B (k + 1)
    have hB' : ∀ k ∈ Finset.Icc 1 m, 1 ≤ (B' k).natDegree := fun k hk ↦ by
      have h1 := Finset.mem_Icc.mp hk
      simp only [B', show k ≠ 0 by omega, ↓reduceIte]
      exact hB (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hc := cfConv_mem_lattice_one (B := B') rfl hB'
    have hB1 : 1 ≤ (B 1).natDegree := hB 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    set D' : ℕ := ∑ k ∈ Finset.Icc 1 m, (B' k).natDegree
    have hsum_eq : ∑ k ∈ Finset.Icc 1 (m + 1), (B k).natDegree = (B 1).natDegree + D' := by
      rw [sum_Icc_one_eq_sum_fin, Fin.sum_univ_succ]; congr 1
      rw [show D' = ∑ i : Fin m, (B' (i.val + 1)).natDegree from sum_Icc_one_eq_sum_fin m _]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [B']
    ext x
    have hmem_succ : x ∈ cfCylinder (m + 1) B ↔
        cfPartialQuot (x : LaurentSeries K) 1 = B 1 ∧
          FracIdeal.ofLaurent (cfRem (x : LaurentSeries K) 1) ∈ cfCylinder m B' := by
      simp only [mem_cfCylinder]
      refine ⟨fun hx ↦ ⟨hx 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩), fun k hk ↦ ?_⟩,
        fun ⟨hx1, hx'⟩ k hk ↦ ?_⟩
      · have h1 := Finset.mem_Icc.mp hk
        rw [cfPartialQuot_ofLaurent_cfRem_one x h1.1,
          show B' k = B (k + 1) by simp [B', show k ≠ 0 by omega]]
        exact hx (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | hlt
        · exact hx1
        · have hj := hx' (k - 1) (Finset.mem_Icc.mpr ⟨by omega,
            by have := (Finset.mem_Icc.mp hk).2; omega⟩)
          rw [cfPartialQuot_ofLaurent_cfRem_one x (by omega), show k - 1 + 1 = k by omega] at hj
          simpa only [B', show k - 1 ≠ 0 by omega, ↓reduceIte,
            show k - 1 + 1 = k by omega] using hj
    rw [hmem_succ, ih rfl hB', cfPartialQuot_one_eq_iff x hB1]
    have hrem_coe : ∀ (_ : (x : LaurentSeries K) ≠ 0)
        (_ : (x : LaurentSeries K)⁻¹ - polyAtInf (B 1) ∈ TauCeti.LaurentSeries.lattice K K 1),
        (FracIdeal.ofLaurent (cfRem (x : LaurentSeries K) 1) : LaurentSeries K) =
          (x : LaurentSeries K)⁻¹ - polyAtInf (B 1) := fun hx0 hy1 ↦ by
      have hpq := (cfPartialQuot_one_eq_iff x hB1).mpr ⟨hx0, hy1⟩
      rw [cfPartialQuot_succ, cfRem_zero, x.tailCutoffProj_coe] at hpq
      rw [FracIdeal.coe_ofLaurent, cfRem_succ_eq_sub_polyAtInf, cfRem_zero, x.tailCutoffProj_coe,
        hpq]
      exact FracIdeal.tailCutoffProj_coe ⟨_, hy1⟩
    have hlhs : (((x : LaurentSeries K) ≠ 0 ∧
        (x : LaurentSeries K)⁻¹ - polyAtInf (B 1) ∈ TauCeti.LaurentSeries.lattice K K 1) ∧
        FracIdeal.ofLaurent (cfRem (x : LaurentSeries K) 1) ∈
          {z : FracIdeal K | (z : LaurentSeries K) - cfConv B' m ∈
            TauCeti.LaurentSeries.lattice K K (2 * (D' : ℤ) + 1)}) ↔
        ((x : LaurentSeries K) ≠ 0 ∧
          (x : LaurentSeries K)⁻¹ - polyAtInf (B 1) ∈ TauCeti.LaurentSeries.lattice K K 1 ∧
          ((x : LaurentSeries K)⁻¹ - polyAtInf (B 1)) - cfConv B' m ∈
            TauCeti.LaurentSeries.lattice K K (2 * (D' : ℤ) + 1)) :=
      ⟨fun ⟨⟨hx0, hy1⟩, hz⟩ ↦ ⟨hx0, hy1, by rwa [Set.mem_ofPred_eq, hrem_coe hx0 hy1] at hz⟩,
       fun ⟨hx0, hy1, hz⟩ ↦ ⟨⟨hx0, hy1⟩, by rw [Set.mem_ofPred_eq, hrem_coe hx0 hy1]; exact hz⟩⟩
    rw [hlhs, inv_step_lattice_iff hB1 hc (by omega : (1 : ℤ) ≤ 2 * (D' : ℤ) + 1) x,
      cfConv_succ_of_zero hB0 hB, hsum_eq, Nat.cast_add,
      show 2 * ((B 1).natDegree : ℤ) + (2 * (D' : ℤ) + 1) =
        2 * (((B 1).natDegree : ℤ) + (D' : ℤ)) + 1 by ring]
    rfl

private theorem cfCylinder_update_zero (m : ℕ) (B : ℕ → Polynomial K) :
    cfCylinder m B = cfCylinder m (Function.update B 0 0) := by
  ext x; simp only [mem_cfCylinder]
  exact forall₂_congr fun k hk ↦ by simp [show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega]

/-- Every continued-fraction cylinder of positive-degree polynomials is open in `FracIdeal K`. -/
theorem isOpen_cfCylinder (m : ℕ) {B : ℕ → Polynomial K}
    (hB : ∀ k ∈ Finset.Icc 1 m, 1 ≤ (B k).natDegree) : IsOpen (cfCylinder m B) := by
  have hB₀ : ∀ k ∈ Finset.Icc 1 m, 1 ≤ (Function.update B 0 0 k).natDegree := fun k hk ↦ by
    simpa [show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega] using hB k hk
  rw [cfCylinder_update_zero, cfCylinder_eq_coset_lattice m (Function.update_self 0 0 B) hB₀]
  exact FracIdeal.isOpen_coset_lattice _ _

end CylinderAlgebraic

section CylinderHaar

variable {F : Type*} [Field F] [Fintype F]

/-- Berthé–Nakada Haar cylinder formula: for any positive-degree partial-quotient prefix
`B 1, ..., B m`, `haarFracIdeal F (cfCylinder m B) = |F|^{-2 ∑_{k=1}^m deg B_k}`. -/
theorem haarFracIdeal_cfCylinder (m : ℕ) (B : ℕ → Polynomial F)
    (hB : ∀ k ∈ Finset.Icc 1 m, 1 ≤ (B k).natDegree) :
    haarFracIdeal F (cfCylinder m B) =
      ((Fintype.card F : ℝ≥0∞) ^ (2 * ∑ k ∈ Finset.Icc 1 m, (B k).natDegree))⁻¹ := by
  let B₀ : ℕ → Polynomial F := Function.update B 0 0
  have hdeg : ∑ k ∈ Finset.Icc 1 m, (B k).natDegree = ∑ k ∈ Finset.Icc 1 m, (B₀ k).natDegree :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp [B₀, show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega]
  have hB₀ : ∀ k ∈ Finset.Icc 1 m, 1 ≤ (B₀ k).natDegree := fun k hk ↦ by
    simpa [B₀, show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega] using hB k hk
  rw [cfCylinder_update_zero, hdeg,
    cfCylinder_eq_coset_lattice m (Function.update_self 0 0 B) hB₀]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    haarFracIdeal_coset_lattice (cfConv_mem_lattice_one (Function.update_self 0 0 B) hB₀)
      (2 * ∑ k ∈ Finset.Icc 1 m, (B₀ k).natDegree)

/-- Real-valued Berthé–Nakada Haar cylinder formula. -/
theorem haarFracIdeal_real_cfCylinder (m : ℕ) (B : ℕ → Polynomial F)
    (hB : ∀ k ∈ Finset.Icc 1 m, 1 ≤ (B k).natDegree) :
    (haarFracIdeal F).real (cfCylinder m B) =
      (Fintype.card F : ℝ) ^ (-(2 * ∑ k ∈ Finset.Icc 1 m, ((B k).natDegree : ℤ))) := by
  rw [Measure.real_def, haarFracIdeal_cfCylinder m B hB, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ← zpow_natCast, ← zpow_neg, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sum]

/-- Exact cardinality of polynomials over `F` of positive degree `h ≥ 1`:
`Nat.card {P : Polynomial F // P.natDegree = h} = (|F| - 1) * |F|^h`. -/
theorem card_natDegree_eq {h : ℕ} (hh : 1 ≤ h) :
    Nat.card {P : Polynomial F // P.natDegree = h} =
      (Fintype.card F - 1) * Fintype.card F ^ h := by
  classical
  have hsum_coeff : ∀ (v : Fin h → F) (k : ℕ),
      (∑ i : Fin h, Polynomial.monomial i.val (v i)).coeff k =
        if hk : k < h then v ⟨k, hk⟩ else 0 := fun v k ↦ by
    rw [coeff_finset_sum_poly]; simp_rw [Polynomial.coeff_monomial_apply]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb; exact ite_eq_right_iff.mpr fun heq ↦ (hb (Fin.ext heq.symm)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega
  let e : {P : Polynomial F // P.natDegree = h} ≃ {c : F // c ≠ 0} × (Fin h → F) :=
    { toFun := fun ⟨P, hP⟩ ↦
        ⟨⟨P.coeff h, by
          have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP; omega
          rw [← hP]; exact Polynomial.leadingCoeff_ne_zero.mpr hP0⟩, fun i ↦ P.coeff i.val⟩
      invFun := fun ⟨⟨c, hc⟩, v⟩ ↦
        ⟨Polynomial.monomial h c + ∑ i : Fin h, Polynomial.monomial i.val (v i),
         Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
          (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
            rw [Polynomial.coeff_add, Polynomial.coeff_monomial_apply, hsum_coeff]
            simp [show k ≠ h by omega, show ¬k < h by omega])
          (by
            rw [Polynomial.coeff_add, Polynomial.coeff_monomial_same, hsum_coeff,
              dite_eq_right (lt_irrefl h), add_zero]; exact hc)⟩
      left_inv := fun ⟨P, hP⟩ ↦ by
        ext k; rw [Polynomial.coeff_add, Polynomial.coeff_monomial_apply, hsum_coeff]
        rcases lt_trichotomy k h with hlt | rfl | hgt
        · simp [hlt.ne, hlt]
        · simp
        · simp only [hgt.ne', ↓reduceIte, not_lt.mpr hgt.le, ↓reduceDIte, add_zero]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hP ▸ hgt)).symm
      right_inv := fun ⟨⟨c, hc⟩, v⟩ ↦ by
        ext1
        · ext; dsimp only; rw [Polynomial.coeff_add, Polynomial.coeff_monomial_same, hsum_coeff,
            dite_eq_right (lt_irrefl h), add_zero]
        · ext j; dsimp only; rw [Polynomial.coeff_add, Polynomial.coeff_monomial_apply, hsum_coeff]
          simp [j.isLt, j.isLt.ne] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl]; simp

variable (F) in
private abbrev PosPoly : Type _ := {P : Polynomial F // 1 ≤ P.natDegree}

omit [Fintype F] in
private theorem countable_posPoly [Finite F] : Countable (PosPoly F) := by
  have _ : Countable (Polynomial F) := countable_polynomial; infer_instance

private def posPolyWeight (P : PosPoly F) : ℝ≥0∞ :=
  ((Fintype.card F : ℝ≥0∞) ^ (2 * P.val.natDegree))⁻¹

private def posPolySeq {m : ℕ} (v : Fin m → PosPoly F) (k : ℕ) : Polynomial F :=
  if h : 1 ≤ k ∧ k ≤ m then (v ⟨k - 1, by omega⟩).val else 0

omit [Fintype F] in
private theorem posPolySeq_apply {m : ℕ} (v : Fin m → PosPoly F) {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) : posPolySeq v k = (v ⟨k - 1, by omega⟩).val :=
  dite_eq_left (⟨hk1, hkm⟩ : 1 ≤ k ∧ k ≤ m)

omit [Fintype F] in
private theorem posPolySeq_succ {m : ℕ} (v : Fin m → PosPoly F) (i : Fin m) :
    posPolySeq v (i.val + 1) = (v i).val := by
  rw [posPolySeq_apply v (by omega) (by omega),
    show (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i from Fin.ext (Nat.add_sub_cancel _ _)]

omit [Fintype F] in
private theorem posPolySeq_deg {m : ℕ} (v : Fin m → PosPoly F) :
    ∀ k ∈ Finset.Icc 1 m, 1 ≤ (posPolySeq v k).natDegree := fun k hk ↦ by
  have h1 := Finset.mem_Icc.mp hk
  rw [posPolySeq_apply v h1.1 h1.2]; exact (v ⟨k - 1, by omega⟩).property

private theorem tsum_posPolyWeight_finset (m : ℕ) (S : Fin m → Set (Polynomial F)) :
    haarFracIdeal F
        {x : FracIdeal F | ∀ i : Fin m, cfPartialQuot (x : LaurentSeries F) (i.val + 1) ∈ S i} =
      ∏ i : Fin m, ∑' P : PosPoly F, Set.indicator (S i) (fun _ ↦ posPolyWeight P) P.val := by
  have _ : Countable (PosPoly F) := countable_posPoly
  let E : Set (FracIdeal F) :=
    {x : FracIdeal F | ∀ i : Fin m, cfPartialQuot (x : LaurentSeries F) (i.val + 1) ∈ S i}
  let U : Set (FracIdeal F) :=
    ⋃ v : {v : Fin m → PosPoly F // ∀ i : Fin m, (v i).val ∈ S i}, cfCylinder m (posPolySeq v.val)
  have hEU_ae : (E : Set (FracIdeal F)) =ᵐ[haarFracIdeal F] U := by
    filter_upwards [ae_not_mem_range_ratFuncAtInf (F := F)] with x hx
    refine ⟨fun hxE ↦ ?_, fun hxU ↦ ?_⟩
    · let v : Fin m → PosPoly F := fun i ↦
        ⟨cfPartialQuot (x : LaurentSeries F) (i.val + 1),
          one_le_natDegree_cfPartialQuot_of_irrational hx (i.val + 1) (by omega)⟩
      refine Set.mem_iUnion.mpr ⟨⟨v, hxE⟩, fun k hk ↦ ?_⟩
      have h1 := Finset.mem_Icc.mp hk
      rw [posPolySeq_apply v h1.1 h1.2]; simp only [v, show k - 1 + 1 = k by omega]
    · rcases Set.mem_iUnion.mp hxU with ⟨⟨v, hvS⟩, hxv⟩; intro i
      have hki := hxv (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [posPolySeq_succ] at hki; rw [hki]; exact hvS i
  have hdisj : Pairwise
      (Disjoint on fun v : {v : Fin m → PosPoly F // ∀ i : Fin m, (v i).val ∈ S i} ↦
        cfCylinder m (posPolySeq v.val)) := by
    intro v₁ v₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    refine hne (Subtype.ext (funext fun i ↦ Subtype.ext ?_))
    have h1 := hx₁ (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h2 := hx₂ (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [posPolySeq_succ] at h1 h2; exact h1.symm.trans h2
  have hterm : ∀ v : Fin m → PosPoly F,
      haarFracIdeal F (cfCylinder m (posPolySeq v)) = ∏ i : Fin m, posPolyWeight (v i) := by
    intro v
    rw [haarFracIdeal_cfCylinder m (posPolySeq v) (posPolySeq_deg v), sum_Icc_one_eq_sum_fin]
    simp_rw [posPolySeq_succ]
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum,
      ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦
        Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
    rfl
  change haarFracIdeal F E = _
  rw [measure_congr hEU_ae,
    measure_iUnion hdisj fun v ↦ (isOpen_cfCylinder m (posPolySeq_deg v.val)).measurableSet]
  have hsub : (∑' v : {v : Fin m → PosPoly F // ∀ i : Fin m, (v i).val ∈ S i},
      haarFracIdeal F (cfCylinder m (posPolySeq v.val))) =
      ∑' v : Fin m → PosPoly F,
        ∏ i : Fin m, Set.indicator (S i) (fun _ ↦ posPolyWeight (v i)) (v i).val := by
    have hrew : (∑' v : {v : Fin m → PosPoly F // ∀ i : Fin m, (v i).val ∈ S i},
        haarFracIdeal F (cfCylinder m (posPolySeq v.val))) =
        ∑' v : {v : Fin m → PosPoly F // ∀ i : Fin m, (v i).val ∈ S i},
          ∏ i : Fin m, posPolyWeight (v.val i) := tsum_congr fun v ↦ hterm v.val
    rw [hrew]
    change (∑' v : {v : Fin m → PosPoly F | ∀ i : Fin m, (v i).val ∈ S i},
        ∏ i : Fin m, posPolyWeight (v.val i)) = _
    rw [tsum_subtype ({v : Fin m → PosPoly F | ∀ i : Fin m, (v i).val ∈ S i})
      (fun v ↦ ∏ i : Fin m, posPolyWeight (v i))]
    refine tsum_congr fun v ↦ ?_
    by_cases hv : ∀ i : Fin m, (v i).val ∈ S i
    · rw [Set.indicator_of_mem hv]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hv i) (fun _ ↦ posPolyWeight (v i))).symm
    · rw [Set.indicator_of_notMem hv]; push Not at hv; rcases hv with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hsub]
  have hfactor : ∀ (n : ℕ) (f : Fin n → PosPoly F → ℝ≥0∞),
      (∑' v : Fin n → PosPoly F, ∏ i : Fin n, f i (v i)) =
        ∏ i : Fin n, ∑' P : PosPoly F, f i P := fun n ↦ by
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      let e : PosPoly F × (Fin n → PosPoly F) ≃ (Fin (n + 1) → PosPoly F) :=
        Fin.consEquiv (fun _ ↦ PosPoly F)
      have hbody : (fun p : PosPoly F × (Fin n → PosPoly F) ↦
          ∏ i : Fin (n + 1), f i (e p i)) =
          fun p ↦ f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
        funext p; rw [Fin.prod_univ_succ]; rfl
      rw [← e.tsum_eq (fun v ↦ ∏ i : Fin (n + 1), f i (v i)), hbody,
        tsum_prod' (f := fun p : PosPoly F × (Fin n → PosPoly F) ↦
          f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))]
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih (fun i ↦ f i.succ),
        Fin.prod_univ_succ]
  exact hfactor m (fun i P ↦ Set.indicator (S i) (fun _ ↦ posPolyWeight P) P.val)

private theorem tsum_posPolyWeight_eq_one : ∑' P : PosPoly F, posPolyWeight P = 1 := by
  have h := tsum_posPolyWeight_finset (F := F) 1 (fun _ ↦ Set.univ)
  simp only [Set.mem_univ, forall_const, Set.ofPred_true, measure_univ, Set.indicator_univ,
    Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at h
  exact h.symm

private theorem haarFracIdeal_cfPartialQuot_mem {j : ℕ} (hj : 1 ≤ j) (A : Set (Polynomial F)) :
    haarFracIdeal F {x : FracIdeal F | cfPartialQuot (x : LaurentSeries F) j ∈ A} =
      ∑' P : PosPoly F, Set.indicator A (fun _ ↦ posPolyWeight P) P.val := by
  let S : Fin j → Set (Polynomial F) := fun i ↦ if i.val + 1 = j then A else Set.univ
  have heq : {x : FracIdeal F | cfPartialQuot (x : LaurentSeries F) j ∈ A} =
      {x : FracIdeal F | ∀ i : Fin j, cfPartialQuot (x : LaurentSeries F) (i.val + 1) ∈ S i} := by
    ext x; simp only [Set.mem_ofPred_eq, S]
    refine ⟨fun hx i ↦ by split_ifs with hi <;> [rwa [hi]; exact Set.mem_univ _],
      fun hx ↦ by simpa [show j - 1 + 1 = j by omega] using hx ⟨j - 1, by omega⟩⟩
  rw [heq, tsum_posPolyWeight_finset,
    Finset.prod_eq_single_of_mem ⟨j - 1, by omega⟩ (Finset.mem_univ _)]
  · simp [S, show j - 1 + 1 = j by omega]
  · intro i _ hi
    simp only [S, show i.val + 1 ≠ j from fun h ↦ hi (Fin.ext (by dsimp; omega)), ↓reduceIte,
      Set.indicator_univ]
    exact tsum_posPolyWeight_eq_one

/-- Single partial-quotient law: for `j ≥ 1` and `deg P ≥ 1`,
`haarFracIdeal F {x | cfPartialQuot x j = P} = |F|^{-2 deg P}`. -/
theorem haarFracIdeal_cfPartialQuot_eq {j : ℕ} (hj : 1 ≤ j) {P : Polynomial F}
    (hP : 1 ≤ P.natDegree) :
    haarFracIdeal F {x : FracIdeal F | cfPartialQuot (x : LaurentSeries F) j = P} =
      ((Fintype.card F : ℝ≥0∞) ^ (2 * P.natDegree))⁻¹ := by
  change haarFracIdeal F
    {x : FracIdeal F | cfPartialQuot (x : LaurentSeries F) j ∈ ({P} : Set _)} = _
  rw [haarFracIdeal_cfPartialQuot_mem hj {P}, tsum_eq_single (⟨P, hP⟩ : PosPoly F)]
  · simp [posPolyWeight]
  · intro Q hQ; exact Set.indicator_of_notMem (fun h ↦ hQ (Subtype.ext h)) _

/-- Real-valued single partial-quotient law. -/
theorem haarFracIdeal_real_cfPartialQuot_eq {j : ℕ} (hj : 1 ≤ j) {P : Polynomial F}
    (hP : 1 ≤ P.natDegree) :
    (haarFracIdeal F).real {x : FracIdeal F | cfPartialQuot (x : LaurentSeries F) j = P} =
      (Fintype.card F : ℝ) ^ (-(2 * (P.natDegree : ℤ))) := by
  rw [Measure.real_def, haarFracIdeal_cfPartialQuot_eq hj hP, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ← zpow_natCast, ← zpow_neg, Nat.cast_mul,
    Nat.cast_ofNat]

/-- Mutual independence of the $\sigma$-algebras generated by the partial quotients
`(fun x ↦ cfPartialQuot (x : LaurentSeries F) (k + 1))_{k : ℕ}` under `haarFracIdeal F`. -/
theorem iIndep_comap_cfPartialQuot :
    iIndep (fun (k : ℕ) ↦ MeasurableSpace.comap
        (fun x : FracIdeal F ↦ cfPartialQuot (x : LaurentSeries F) (k + 1)) ⊤)
      (haarFracIdeal F) := by
  rw [iIndep_iff]; intro s f hf; classical
  have hS : ∀ i : ℕ, ∃ A : Set (Polynomial F),
      i ∈ s → f i = {x : FracIdeal F | cfPartialQuot (x : LaurentSeries F) (i + 1) ∈ A} := by
    intro i; by_cases hi : i ∈ s
    · rcases hf i hi with ⟨A, -, hA⟩; exact ⟨A, fun _ ↦ hA.symm⟩
    · exact ⟨Set.univ, fun h ↦ (hi h).elim⟩
  choose A hA using hS
  let m : ℕ := s.sup id + 1
  let S : Fin m → Set (Polynomial F) := fun j ↦ if j.val ∈ s then A j.val else Set.univ
  have hinter : (⋂ i ∈ s, f i) =
      {x : FracIdeal F | ∀ j : Fin m, cfPartialQuot (x : LaurentSeries F) (j.val + 1) ∈ S j} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
    refine ⟨fun hx j ↦ ?_, fun hx i hi ↦ ?_⟩
    · split_ifs with hj
      · have hxj := hx j.val hj; rwa [hA j.val hj] at hxj
      · exact Set.mem_univ _
    · have hxi := hx ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
      simp only [hi, ↓reduceIte] at hxi; rw [hA i hi]; exact hxi
  rw [hinter, tsum_posPolyWeight_finset]
  let sFin : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.val ∈ s
  rw [← Finset.prod_subset (Finset.subset_univ sFin)]
  · refine Finset.prod_bij (fun j _ ↦ j.val) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩) fun j hj ↦ ?_
    have hjs := (Finset.mem_filter.mp hj).2
    simp only [S, hjs, ↓reduceIte]; rw [hA j.val hjs, haarFracIdeal_cfPartialQuot_mem (by omega)]
  · intro j _ hj
    simp only [S, show j.val ∉ s from fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
      ↓reduceIte, Set.indicator_univ]
    exact tsum_posPolyWeight_eq_one

omit [Fintype F] in
private theorem measurableSet_cfPartialQuot_mem [Finite F] {j : ℕ} (hj : 1 ≤ j)
    (A : Set (Polynomial F)) :
    MeasurableSet {x : FracIdeal F | cfPartialQuot (x : LaurentSeries F) j ∈ A} := by
  have _ : Countable (PosPoly F) := countable_posPoly
  let E : Set (FracIdeal F) := {x : FracIdeal F | cfPartialQuot (x : LaurentSeries F) j ∈ A}
  let Rat : Set (FracIdeal F) :=
    {x : FracIdeal F | (x : LaurentSeries F) ∈ Set.range (ratFuncAtInf (K := F))}
  let U : Set (FracIdeal F) :=
    ⋃ v : {v : Fin j → PosPoly F // (v ⟨j - 1, by omega⟩).val ∈ A}, cfCylinder j (posPolySeq v.val)
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun v ↦ (isOpen_cfCylinder j (posPolySeq_deg v.val)).measurableSet
  have hsplit : E = (U \ Rat) ∪ (E ∩ Rat) := by
    ext x; by_cases hxR : x ∈ Rat
    · simp only [Set.mem_union, Set.mem_sdiff, hxR, not_true_eq_false, and_false, false_or,
        Set.mem_inter_iff, and_true]
    · simp only [Set.mem_union, Set.mem_sdiff, hxR, not_false_eq_true, and_true,
        Set.mem_inter_iff, and_false, or_false]
      refine ⟨fun hxE ↦ ?_, fun hxU ↦ ?_⟩
      · let v : Fin j → PosPoly F := fun i ↦
          ⟨cfPartialQuot (x : LaurentSeries F) (i.val + 1),
            one_le_natDegree_cfPartialQuot_of_irrational hxR (i.val + 1) (by omega)⟩
        have hvA : (v ⟨j - 1, by omega⟩).val ∈ A := by
          simp only [v, show j - 1 + 1 = j by omega]; exact hxE
        refine Set.mem_iUnion.mpr ⟨⟨v, hvA⟩, fun k hk ↦ ?_⟩
        have hb := Finset.mem_Icc.mp hk
        rw [posPolySeq_apply v hb.1 hb.2]; simp only [v, show k - 1 + 1 = k by omega]
      · rcases Set.mem_iUnion.mp hxU with ⟨⟨v, hvA⟩, hxv⟩
        have hkj := hxv j (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)
        rw [posPolySeq_apply v hj le_rfl] at hkj
        change cfPartialQuot (x : LaurentSeries F) j ∈ A; rw [hkj]; exact hvA
  change MeasurableSet E; rw [hsplit]
  exact (hU_meas.diff countable_rat_in_fracIdeal.measurableSet).union
    (countable_rat_in_fracIdeal.mono Set.inter_subset_right).measurableSet

omit [Fintype F] in
private theorem measurable_natDegree_cfPartialQuot [Finite F] {j : ℕ} (hj : 1 ≤ j) :
    Measurable (fun x : FracIdeal F ↦ (cfPartialQuot (x : LaurentSeries F) j).natDegree) :=
  fun s _ ↦ measurableSet_cfPartialQuot_mem hj (Polynomial.natDegree ⁻¹' s)

/-- Mutual independence of the partial-quotient degrees under `haarFracIdeal F`. -/
theorem iIndepFun_natDegree_cfPartialQuot :
    iIndepFun (fun (k : ℕ) (x : FracIdeal F) ↦
      (cfPartialQuot (x : LaurentSeries F) (k + 1)).natDegree) (haarFracIdeal F) :=
  iIndep_of_iIndep_of_le (iIndep_comap_cfPartialQuot (F := F)) fun _ _ ⟨t, _, ht⟩ ↦
    ⟨Polynomial.natDegree ⁻¹' t, trivial, ht⟩

/-- Identical distribution of the partial-quotient degrees for any two positive indices. -/
theorem identDistrib_natDegree_cfPartialQuot (j k : ℕ) :
    IdentDistrib
      (fun x : FracIdeal F ↦ (cfPartialQuot (x : LaurentSeries F) (j + 1)).natDegree)
      (fun x : FracIdeal F ↦ (cfPartialQuot (x : LaurentSeries F) (k + 1)).natDegree)
      (haarFracIdeal F) (haarFracIdeal F) := by
  have hm_j := measurable_natDegree_cfPartialQuot (F := F) (j := j + 1) (by omega)
  have hm_k := measurable_natDegree_cfPartialQuot (F := F) (j := k + 1) (by omega)
  refine ⟨hm_j.aemeasurable, hm_k.aemeasurable, ?_⟩
  ext s hs; rw [Measure.map_apply hm_j hs, Measure.map_apply hm_k hs]
  change haarFracIdeal F {x : FracIdeal F |
      cfPartialQuot (x : LaurentSeries F) (j + 1) ∈ Polynomial.natDegree ⁻¹' s} =
    haarFracIdeal F {x : FracIdeal F |
      cfPartialQuot (x : LaurentSeries F) (k + 1) ∈ Polynomial.natDegree ⁻¹' s}
  rw [haarFracIdeal_cfPartialQuot_mem (by omega), haarFracIdeal_cfPartialQuot_mem (by omega)]

/-- Exact `ENNReal` geometric law of partial-quotient degrees for `j ≥ 1`, `h ≥ 1`. -/
theorem haarFracIdeal_natDegree_cfPartialQuot_eq {j h : ℕ} (hj : 1 ≤ j) (hh : 1 ≤ h) :
    haarFracIdeal F {x : FracIdeal F | (cfPartialQuot (x : LaurentSeries F) j).natDegree = h} =
      ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) * ((Fintype.card F : ℝ≥0∞) ^ h)⁻¹ := by
  change haarFracIdeal F
      {x : FracIdeal F |
        cfPartialQuot (x : LaurentSeries F) j ∈ {P : Polynomial F | P.natDegree = h}} = _
  rw [haarFracIdeal_cfPartialQuot_mem hj]
  let e : {P : Polynomial F // P.natDegree = h} → PosPoly F := fun P ↦ ⟨P.val, by omega⟩
  have he_inj : Function.Injective e :=
    fun _ _ h' ↦ Subtype.ext (congrArg (Subtype.val : PosPoly F → Polynomial F) h')
  let g : PosPoly F → ℝ≥0∞ :=
    fun Q ↦ Set.indicator {R : Polynomial F | R.natDegree = h} (fun _ ↦ posPolyWeight Q) Q.val
  have hsum : (∑' P : PosPoly F, g P) =
      ∑' _ : {P : Polynomial F // P.natDegree = h}, ((Fintype.card F : ℝ≥0∞) ^ (2 * h))⁻¹ := by
    have h2 : (∑' P : {P : Polynomial F // P.natDegree = h}, g (e P)) =
        ∑' _ : {P : Polynomial F // P.natDegree = h}, ((Fintype.card F : ℝ≥0∞) ^ (2 * h))⁻¹ :=
      tsum_congr fun P ↦ by
        change Set.indicator {R : Polynomial F | R.natDegree = h}
            (fun _ ↦ posPolyWeight ⟨P.val, _⟩) P.val = _
        rw [Set.indicator_of_mem P.property, posPolyWeight, P.property]
    rw [← h2, ← tsum_range g he_inj, tsum_subtype (Set.range e) g]
    refine tsum_congr fun Q ↦ ?_
    by_cases hQ : Q.val.natDegree = h
    · exact (Set.indicator_of_mem (⟨⟨Q.val, hQ⟩, Subtype.ext rfl⟩ : Q ∈ Set.range e) g).symm
    · have hnot : Q ∉ Set.range e := by
        rintro ⟨⟨P, hP⟩, hPQ⟩
        exact hQ ((congrArg (fun R : PosPoly F ↦ R.val.natDegree) hPQ).symm.trans hP)
      rw [Set.indicator_of_notMem hnot, show g Q = 0 from Set.indicator_of_notMem hQ _]
  change ∑' P : PosPoly F, g P = _; rw [hsum]
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have _ : Finite {P : Polynomial F // P.natDegree = h} :=
    Nat.finite_of_card_ne_zero
      (by rw [card_natDegree_eq hh]; exact mul_ne_zero (by omega) (pow_ne_zero h (by omega)))
  have _ : Fintype {P : Polynomial F // P.natDegree = h} := Fintype.ofFinite _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    card_natDegree_eq hh, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  congr 1
  have hq0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqtop : (Fintype.card F : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [two_mul, pow_add,
    ENNReal.mul_inv (Or.inl (pow_ne_zero h hq0)) (Or.inl (ENNReal.pow_ne_top hqtop)),
    ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero h hq0) (ENNReal.pow_ne_top hqtop), one_mul]

/-- Real-valued geometric law `( |F| - 1 ) * |F|^{-h}` of partial-quotient degrees. -/
theorem haarFracIdeal_real_natDegree_cfPartialQuot_eq {j h : ℕ} (hj : 1 ≤ j) (hh : 1 ≤ h) :
    (haarFracIdeal F).real
        {x : FracIdeal F | (cfPartialQuot (x : LaurentSeries F) j).natDegree = h} =
      ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (-(h : ℤ)) := by
  rw [Measure.real_def, haarFracIdeal_natDegree_cfPartialQuot_eq hj hh, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card), Nat.cast_one,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ← zpow_natCast, ← zpow_neg]

/-- Equivalent geometric form `(1 - |F|⁻¹) * |F|^{-(h - 1)}` for `j ≥ 1`, `h ≥ 1`. -/
theorem haarFracIdeal_real_natDegree_cfPartialQuot_eq' {j h : ℕ} (hj : 1 ≤ j) (hh : 1 ≤ h) :
    (haarFracIdeal F).real
        {x : FracIdeal F | (cfPartialQuot (x : LaurentSeries F) j).natDegree = h} =
      (1 - (Fintype.card F : ℝ)⁻¹) * (Fintype.card F : ℝ) ^ (-((h : ℤ) - 1)) := by
  rw [haarFracIdeal_real_natDegree_cfPartialQuot_eq hj hh]
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show -((h : ℤ) - 1) = -(h : ℤ) + 1 by ring, zpow_add₀ hq, zpow_one]; field_simp [hq]

private theorem integrable_and_integral_natDegree {j : ℕ} (hj : 1 ≤ j) :
    Integrable
      (fun x : FracIdeal F ↦ ((cfPartialQuot (x : LaurentSeries F) j).natDegree : ℝ))
      (haarFracIdeal F) ∧
    ∫ x, ((cfPartialQuot (x : LaurentSeries F) j).natDegree : ℝ) ∂(haarFracIdeal F) =
      (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq1 : (Fintype.card F : ℝ) - 1 ≠ 0 := by linarith
  have hr_lt : ‖(Fintype.card F : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hq0.le)]; exact inv_lt_one_of_one_lt₀ hq
  let F_fn : ℕ → FracIdeal F → ℝ := fun h x ↦
    Set.indicator {y : FracIdeal F | (cfPartialQuot (y : LaurentSeries F) j).natDegree = h}
      (fun _ ↦ (h : ℝ)) x
  have hmeas_set : ∀ h : ℕ,
      MeasurableSet {y : FracIdeal F | (cfPartialQuot (y : LaurentSeries F) j).natDegree = h} :=
    fun h ↦ (measurable_natDegree_cfPartialQuot hj) (MeasurableSet.singleton h)
  have hF_int : ∀ h : ℕ, Integrable (F_fn h) (haarFracIdeal F) := fun h ↦
    (integrable_const (h : ℝ)).indicator (hmeas_set h)
  have hF_nn : ∀ h x, 0 ≤ F_fn h x := fun h x ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  have hF_eval : ∀ h : ℕ,
      ∫ x, F_fn h x ∂(haarFracIdeal F) =
        ((Fintype.card F : ℝ) - 1) * ((h : ℝ) * ((Fintype.card F : ℝ)⁻¹) ^ h) := fun h ↦ by
    rw [integral_indicator (hmeas_set h), setIntegral_const, smul_eq_mul]
    cases h with
    | zero => simp
    | succ k =>
      rw [haarFracIdeal_real_natDegree_cfPartialQuot_eq hj (Nat.succ_pos k), zpow_neg,
        zpow_natCast, ← inv_pow, pow_succ']; ring
  have hF_sum : Summable fun h : ℕ ↦ ∫ x, ‖F_fn h x‖ ∂(haarFracIdeal F) := by
    simp_rw [fun h x ↦ Real.norm_of_nonneg (hF_nn h x), hF_eval]
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hr_lt).summable.mul_left
      ((Fintype.card F : ℝ) - 1)
  have hpt : (fun x : FracIdeal F ↦ ((cfPartialQuot (x : LaurentSeries F) j).natDegree : ℝ)) =
      fun x ↦ ∑' h : ℕ, F_fn h x := by
    funext x; symm; rw [tsum_eq_single (cfPartialQuot (x : LaurentSeries F) j).natDegree]
    · simp [F_fn]
    · intro h hne; exact Set.indicator_of_notMem (fun hx ↦ hne (Eq.symm hx)) _
  refine ⟨⟨(measurable_from_top.comp
      (measurable_natDegree_cfPartialQuot hj)).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_eNorm]
    have hsplit : ∀ᵐ (x : FracIdeal F) ∂(haarFracIdeal F),
        ‖((cfPartialQuot (x : LaurentSeries F) j).natDegree : ℝ)‖ₑ =
          ∑' h : ℕ, ENNReal.ofReal (F_fn h x) :=
      Filter.Eventually.of_forall fun (x : FracIdeal F) ↦ by
        rw [tsum_eq_single (cfPartialQuot (x : LaurentSeries F) j).natDegree]
        · simp [F_fn]
        · intro h hne
          rw [show F_fn h x = 0 from Set.indicator_of_notMem (fun hx ↦ hne (Eq.symm hx)) _,
            ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hsplit,
      lintegral_tsum (f := fun h x ↦ ENNReal.ofReal (F_fn h x)) fun h ↦
        (ENNReal.measurable_ofReal.comp (measurable_const.indicator (hmeas_set h))).aemeasurable]
    have hterm : ∀ h : ℕ, ∫⁻ x, ENNReal.ofReal (F_fn h x) ∂(haarFracIdeal F) =
        ENNReal.ofReal (∫ x, ‖F_fn h x‖ ∂(haarFracIdeal F)) := fun h ↦ by
      simp_rw [Real.norm_of_nonneg (hF_nn h _)]
      exact (ofReal_integral_eq_lintegral_ofReal (hF_int h)
        (Filter.Eventually.of_forall (hF_nn h))).symm
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun h ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_lt_top
  · rw [hpt, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    simp_rw [hF_eval]; rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hr_lt]
    field_simp [hq0.ne', hq1]

/-- Expectation of the $j$-th partial-quotient degree (`j ≥ 1`) under `haarFracIdeal F`:
`∫ x, (cfPartialQuot x j).natDegree ∂(haarFracIdeal F) = |F| / (|F| - 1)`. -/
theorem integral_natDegree_cfPartialQuot {j : ℕ} (hj : 1 ≤ j) :
    ∫ x, ((cfPartialQuot (x : LaurentSeries F) j).natDegree : ℝ) ∂(haarFracIdeal F) =
      (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) :=
  (integrable_and_integral_natDegree hj).2

/-- Positive-characteristic Khinchin strong law of large numbers: for `haarFracIdeal F`-almost
every `x : FracIdeal F`, `(1 / j) ∑_{k=1}^j deg(a_k(x)) → |F| / (|F| - 1)`. -/
theorem ae_tendsto_sum_natDegree_cfPartialQuot_div :
    ∀ᵐ (x : FracIdeal F) ∂(haarFracIdeal F),
      Tendsto (fun j : ℕ ↦
        (∑ k ∈ Finset.Icc 1 j, ((cfPartialQuot (x : LaurentSeries F) k).natDegree : ℝ)) / (j : ℝ))
        atTop (nhds ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1))) := by
  let X : ℕ → FracIdeal F → ℝ := fun k x ↦
    ((cfPartialQuot (x : LaurentSeries F) (k + 1)).natDegree : ℝ)
  have hslln := strong_law_ae X (integrable_and_integral_natDegree (F := F) (j := 1) le_rfl).1
    (fun _ _ hij ↦ ((iIndepFun_natDegree_cfPartialQuot (F := F)).indepFun hij).comp
      measurable_from_top measurable_from_top)
    (fun i ↦ (identDistrib_natDegree_cfPartialQuot i 0).comp measurable_from_top)
  rw [integral_natDegree_cfPartialQuot (F := F) (j := 1) le_rfl] at hslln
  filter_upwards [hslln] with x hx
  have hrew : (fun j : ℕ ↦
      (∑ k ∈ Finset.Icc 1 j, ((cfPartialQuot (x : LaurentSeries F) k).natDegree : ℝ)) / (j : ℝ)) =
      fun j : ℕ ↦ (j : ℝ)⁻¹ • (∑ i ∈ Finset.range j, X i x) := by
    funext j; rw [smul_eq_mul, inv_mul_eq_div, sum_Icc_one_eq_sum_range]
  rw [hrew]; exact hx

/-- Concrete non-vacuity witness over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$:
$\xi = [0; z, z, \dots]$ belongs to `FracIdeal (ZMod 2)` and lies in every constant-$z$ cylinder
of Haar measure $2^{-2m}$, while the expected partial-quotient degree is $2$. -/
theorem haarFracIdeal_zmodTwo_witness :
    (∀ m : ℕ,
      FracIdeal.ofLaurent (cfLimit cfSeqZModTwoX) ∈ cfCylinder m cfSeqZModTwoX ∧
        haarFracIdeal (ZMod 2) (cfCylinder m cfSeqZModTwoX) = ((2 : ℝ≥0∞) ^ (2 * m))⁻¹) ∧
      ∫ x, ((cfPartialQuot (x : LaurentSeries (ZMod 2)) 1).natDegree : ℝ)
        ∂(haarFracIdeal (ZMod 2)) = 2 := by
  have _ : LocallyCompactSpace (FracIdeal (ZMod 2)) := inferInstance
  have hdeg_all : ∀ k ≥ 1, 1 ≤ (cfSeqZModTwoX k).natDegree := by
    rintro (_ | n) hn
    · omega
    · change 1 ≤ (Polynomial.X : Polynomial (ZMod 2)).natDegree; rw [Polynomial.natDegree_X]
  refine ⟨fun m ↦ ⟨?_, ?_⟩, ?_⟩
  · intro k hk
    rw [FracIdeal.coe_ofLaurent,
      cfPartialQuot_succ_eq_of_eq_tailCutoffProj (tailCutoffProj_tailCutoffProj (ZMod 2) 1 _) k
        (Finset.mem_Icc.mp hk).1, cfPartialQuot_zmodTwo_X.2]
  · rw [haarFracIdeal_cfCylinder m cfSeqZModTwoX (fun k hk ↦ hdeg_all k (Finset.mem_Icc.mp hk).1),
      ZMod.card]
    congr 2
    rw [sum_Icc_one_eq_sum_range, Finset.sum_congr rfl fun _ _ ↦ by
      change (Polynomial.X : Polynomial (ZMod 2)).natDegree = 1; exact Polynomial.natDegree_X,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  · rw [integral_natDegree_cfPartialQuot (F := ZMod 2) le_rfl, ZMod.card]; norm_num

end CylinderHaar
end LaurentSeries
end
