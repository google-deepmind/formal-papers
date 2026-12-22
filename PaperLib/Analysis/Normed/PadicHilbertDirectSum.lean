module

public import PaperLib.Analysis.NormedSpace.PadicHilbert
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Summation
public import TauCeti.Topology.MetricSpace.Ultra.Prod

/-!
# Direct Sums and Bilinear API for Non-Archimedean Inner Product Spaces

This module extends `PaperLib.Analysis.NormedSpace.PadicHilbert` with a bundled bilinear and
extensionality API for `NormedSpace.PadicInnerProductSpace`, an anisotropy predicate, the right
pairing continuous linear functional, and canonical direct-sum instances on the scalar field `K`,
binary products `X × Y`, finite direct sums `ι → X`, and discrete `c₀`-direct sums `C₀(I, X)`.

Over an ultrametric normed field `K`, the strong triangle inequality ensures that coordinatewise
sums (finite on `X × Y` and `ι → X`, and unconditionally convergent on `C₀(I, X)` when `K` is
complete and `I` is discrete) preserve the Cauchy--Schwarz norm contractivity bound
`‖padicInner K x y‖ ≤ ‖x‖ * ‖y‖` with respect to the supremum norm.

## Main declarations

* `NormedSpace.PadicInnerProductSpace.eq_zero_of_forall_padicInner_eq_zero_left`,
  `NormedSpace.PadicInnerProductSpace.eq_zero_of_forall_padicInner_eq_zero_right`,
  `NormedSpace.PadicInnerProductSpace.eq_of_forall_padicInner_eq_left`,
  `NormedSpace.PadicInnerProductSpace.eq_of_forall_padicInner_eq_right`: nondegeneracy and
  extensionality rules for `padicInner`.
* `NormedSpace.PadicInnerProductSpace.padicInner_add_left`,
  `NormedSpace.PadicInnerProductSpace.padicInner_add_right`,
  `NormedSpace.PadicInnerProductSpace.padicInner_zero_left`,
  `NormedSpace.PadicInnerProductSpace.padicInner_zero_right`,
  `NormedSpace.PadicInnerProductSpace.padicInner_smul_left`,
  `NormedSpace.PadicInnerProductSpace.padicInner_smul_right`,
  `NormedSpace.PadicInnerProductSpace.padicInner_neg_left`,
  `NormedSpace.PadicInnerProductSpace.padicInner_neg_right`,
  `NormedSpace.PadicInnerProductSpace.padicInner_sub_left`,
  `NormedSpace.PadicInnerProductSpace.padicInner_sub_right`,
  `NormedSpace.PadicInnerProductSpace.padicInner_sum_left`,
  `NormedSpace.PadicInnerProductSpace.padicInner_sum_right`: bilinear `simp`/`grind` calculus for
  `padicInner`.
* `NormedSpace.PadicInnerProductSpace.IsAnisotropic`,
  `NormedSpace.PadicInnerProductSpace.isAnisotropic_def`,
  `NormedSpace.PadicInnerProductSpace.isAnisotropic_iff`,
  `NormedSpace.PadicInnerProductSpace.isAnisotropic_self`: anisotropy predicate and verification on
  the base field `K`.
* `NormedSpace.PadicInnerProductSpace.innerRightCLM`,
  `NormedSpace.PadicInnerProductSpace.innerRightCLM_apply`,
  `NormedSpace.PadicInnerProductSpace.norm_innerRightCLM_le`: continuous linear functional
  `y ↦ padicInner K x y` and its operator-norm bound.
* `NormedSpace.instPadicInnerProductSpaceSelf`, `NormedSpace.padicInner_self_apply`,
  `NormedSpace.isPadicHilbertSpace_self`: base-field non-Archimedean inner product space `K`.
* `NormedSpace.instPadicInnerProductSpaceProd`, `NormedSpace.padicInner_prod_apply`,
  `NormedSpace.isPadicHilbertSpace_prod`: binary direct sum `X × Y`.
* `NormedSpace.instPadicInnerProductSpacePiOfSpace`, `NormedSpace.padicInner_piOfSpace_apply`,
  `NormedSpace.padicInner_pi_single_left`, `NormedSpace.padicInner_pi_single_right`,
  `NormedSpace.isPadicHilbertSpace_pi_of_space`: finite direct sum `ι → X`.
* `NormedSpace.PadicInnerProductSpace.summable_padicInner_zeroAtInfty`,
  `NormedSpace.instPadicInnerProductSpaceC0OfSpace`, `NormedSpace.padicInner_c0OfSpace_apply`,
  `NormedSpace.padicInner_c0_single_left`, `NormedSpace.padicInner_c0_single_right`,
  `NormedSpace.isPadicHilbertSpace_c0_of_space`,
  `NormedSpace.PadicInnerProductSpace.tendsto_norm_cofinite_int_iff`: discrete `c₀`-direct sum
  `C₀(I, X)` and two-sided decay characterization on `ℤ`.

## References

* K. Mahesh Krishna, *p-adic Magic Contractions, p-adic von Neumann Inequality and p-adic
  Sz.-Nagy Dilation*, arXiv:2209.12012 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ZeroAtInfty

namespace NormedSpace

namespace PadicInnerProductSpace

/-! ### Bilinear calculus, extensionality, anisotropy, and right-pairing functionals -/

section BilinearAPI

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [PadicInnerProductSpace K X]

/-- Left nondegeneracy of `padicInner`: if `padicInner K x y = 0` for all `y`, then `x = 0`. -/
theorem eq_zero_of_forall_padicInner_eq_zero_left {x : X}
    (h : ∀ y : X, NormedSpace.padicInner K x y = 0) : x = 0 :=
  isPadicInnerProduct_padicInner.eq_zero_of_forall_right h

/-- Right nondegeneracy of `padicInner`: if `padicInner K x y = 0` for all `x`, then `y = 0`. -/
theorem eq_zero_of_forall_padicInner_eq_zero_right {y : X}
    (h : ∀ x : X, NormedSpace.padicInner K x y = 0) : y = 0 :=
  isPadicInnerProduct_padicInner.eq_zero_of_forall_left h

@[simp, grind =]
theorem padicInner_add_left (x y z : X) :
    NormedSpace.padicInner K (x + y) z =
      NormedSpace.padicInner K x z + NormedSpace.padicInner K y z :=
  isPadicInnerProduct_padicInner.add_left x y z

@[simp, grind =]
theorem padicInner_add_right (x y z : X) :
    NormedSpace.padicInner K x (y + z) =
      NormedSpace.padicInner K x y + NormedSpace.padicInner K x z :=
  isPadicInnerProduct_padicInner.add_right x y z

@[simp, grind =]
theorem padicInner_zero_left (y : X) : NormedSpace.padicInner K (0 : X) y = 0 :=
  isPadicInnerProduct_padicInner.zero_left y

@[simp, grind =]
theorem padicInner_zero_right (x : X) : NormedSpace.padicInner K x (0 : X) = 0 :=
  isPadicInnerProduct_padicInner.zero_right x

@[simp, grind =]
theorem padicInner_smul_left (α : K) (x y : X) :
    NormedSpace.padicInner K (α • x) y = α * NormedSpace.padicInner K x y :=
  isPadicInnerProduct_padicInner.smul_left α x y

@[simp, grind =]
theorem padicInner_smul_right (α : K) (x y : X) :
    NormedSpace.padicInner K x (α • y) = α * NormedSpace.padicInner K x y :=
  isPadicInnerProduct_padicInner.smul_right α x y

@[simp, grind =]
theorem padicInner_neg_left (x y : X) :
    NormedSpace.padicInner K (-x) y = -NormedSpace.padicInner K x y :=
  isPadicInnerProduct_padicInner.neg_left x y

@[simp, grind =]
theorem padicInner_neg_right (x y : X) :
    NormedSpace.padicInner K x (-y) = -NormedSpace.padicInner K x y :=
  isPadicInnerProduct_padicInner.neg_right x y

@[simp, grind =]
theorem padicInner_sub_left (x y z : X) :
    NormedSpace.padicInner K (x - y) z =
      NormedSpace.padicInner K x z - NormedSpace.padicInner K y z :=
  isPadicInnerProduct_padicInner.sub_left x y z

@[simp, grind =]
theorem padicInner_sub_right (x y z : X) :
    NormedSpace.padicInner K x (y - z) =
      NormedSpace.padicInner K x y - NormedSpace.padicInner K x z :=
  isPadicInnerProduct_padicInner.sub_right x y z

@[simp, grind =]
theorem padicInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → X) (y : X) :
    NormedSpace.padicInner K (∑ i ∈ s, f i) y = ∑ i ∈ s, NormedSpace.padicInner K (f i) y :=
  isPadicInnerProduct_padicInner.sum_left s f y

@[simp, grind =]
theorem padicInner_sum_right {ι : Type*} (x : X) (s : Finset ι) (f : ι → X) :
    NormedSpace.padicInner K x (∑ i ∈ s, f i) = ∑ i ∈ s, NormedSpace.padicInner K x (f i) :=
  isPadicInnerProduct_padicInner.sum_right x s f

/-- Left extensionality via `padicInner`: if `padicInner K x z = padicInner K y z` for every `z`,
then `x = y`. -/
theorem eq_of_forall_padicInner_eq_left {x y : X}
    (h : ∀ z : X, NormedSpace.padicInner K x z = NormedSpace.padicInner K y z) : x = y :=
  sub_eq_zero.mp <| eq_zero_of_forall_padicInner_eq_zero_left (K := K) fun z ↦ by
    rw [padicInner_sub_left, h z, sub_self]

/-- Right extensionality via `padicInner`: if `padicInner K z x = padicInner K z y` for every `z`,
then `x = y`. -/
theorem eq_of_forall_padicInner_eq_right {x y : X}
    (h : ∀ z : X, NormedSpace.padicInner K z x = NormedSpace.padicInner K z y) : x = y :=
  sub_eq_zero.mp <| eq_zero_of_forall_padicInner_eq_zero_right (K := K) fun z ↦ by
    rw [padicInner_sub_right, h z, sub_self]

/-- Pairing on the left with a fixed vector `x : X` as a continuous `K`-linear functional
`y ↦ padicInner K x y`. -/
def innerRightCLM (x : X) : X →L[K] K :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ NormedSpace.padicInner K x y
      map_add' := fun y z ↦ padicInner_add_right x y z
      map_smul' := fun α y ↦ by simp }
    ‖x‖ fun y ↦ norm_padicInner_le x y

@[simp, grind =]
theorem innerRightCLM_apply (x y : X) :
    innerRightCLM (K := K) x y = NormedSpace.padicInner K x y := by
  unfold innerRightCLM
  rfl

end BilinearAPI

/-- Over a nontrivially normed ultrametric field `K`, the operator norm of `innerRightCLM x` is
bounded above by `‖x‖`. -/
theorem norm_innerRightCLM_le {K X : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [PadicInnerProductSpace K X] (x : X) :
    ‖innerRightCLM (K := K) x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by
    simpa only [innerRightCLM_apply] using norm_padicInner_le (K := K) x y

section Anisotropic

/-- A non-Archimedean inner product space `X` over `K` is *anisotropic* if `padicInner K x x = 0`
implies `x = 0` for every `x : X` (there are no nonzero isotropic vectors). -/
def IsAnisotropic (K X : Type*) [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [PadicInnerProductSpace K X] : Prop :=
  ∀ x : X, NormedSpace.padicInner K x x = 0 → x = 0

/-- Definitional unfolding equality for `NormedSpace.PadicInnerProductSpace.IsAnisotropic`. -/
theorem isAnisotropic_def (K X : Type*) [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [PadicInnerProductSpace K X] :
    IsAnisotropic K X = (∀ x : X, NormedSpace.padicInner K x x = 0 → x = 0) := by
  unfold IsAnisotropic
  rfl

@[simp, grind =]
theorem isAnisotropic_iff {K X : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [PadicInnerProductSpace K X] :
    IsAnisotropic K X ↔ ∀ x : X, NormedSpace.padicInner K x x = 0 → x = 0 :=
  Iff.rfl

end Anisotropic

end PadicInnerProductSpace

/-! ### Canonical direct-sum instances on `K`, `X × Y`, and `ι → X` -/

section BaseAndFiniteSums

variable {K X Y : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedAddCommGroup Y] [IsUltrametricDist Y] [NormedSpace K Y]

/-- Any ultrametric normed field `K` is a non-Archimedean inner product space over itself with
pairing `padicInner K x y = x * y`. -/
instance instPadicInnerProductSpaceSelf : PadicInnerProductSpace K K where
  padicInner x y := x * y
  isPadicInnerProduct_padicInner :=
    ⟨‹IsUltrametricDist K›, ‹IsUltrametricDist K›,
      fun x hx ↦ by simpa using hx 1,
      fun x y ↦ mul_comm x y,
      fun α x y z ↦ by simp only [smul_eq_mul]; ring,
      fun x y ↦ norm_mul_le x y⟩

@[simp, grind =]
theorem padicInner_self_apply (x y : K) : padicInner K x y = x * y :=
  rfl

/-- The base field `K` is anisotropic as a non-Archimedean inner product space over itself. -/
theorem PadicInnerProductSpace.isAnisotropic_self :
    PadicInnerProductSpace.IsAnisotropic K K :=
  fun _ hx ↦ mul_self_eq_zero.mp hx

/-- Any complete ultrametric normed field `K` is a $p$-adic Hilbert space over itself. -/
theorem isPadicHilbertSpace_self (K : Type*) [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] :
    IsPadicHilbertSpace K K :=
  PadicInnerProductSpace.isPadicHilbertSpace K K

/-- The binary direct sum `X × Y` of two non-Archimedean inner product spaces over `K` is a
non-Archimedean inner product space with the max norm and inner product
`padicInner K p q = padicInner K p.1 q.1 + padicInner K p.2 q.2`. -/
instance instPadicInnerProductSpaceProd
    [PadicInnerProductSpace K X] [PadicInnerProductSpace K Y] :
    PadicInnerProductSpace K (X × Y) where
  padicInner p q := padicInner K p.1 q.1 + padicInner K p.2 q.2
  isPadicInnerProduct_padicInner := by
    refine ⟨‹IsUltrametricDist K›, inferInstance, ?_, ?_, ?_, ?_⟩
    · intro p hp
      ext
      · exact PadicInnerProductSpace.eq_zero_of_forall_padicInner_eq_zero_left (K := K) fun x ↦ by
          simpa using hp (x, 0)
      · exact PadicInnerProductSpace.eq_zero_of_forall_padicInner_eq_zero_left (K := K) fun y ↦ by
          simpa using hp (0, y)
    · intro p q
      exact congrArg₂ (· + ·) (PadicInnerProductSpace.padicInner_symm (K := K) p.1 q.1)
        (PadicInnerProductSpace.padicInner_symm (K := K) p.2 q.2)
    · intro α p q r
      dsimp only
      simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
        PadicInnerProductSpace.padicInner_add_left, PadicInnerProductSpace.padicInner_smul_left]
      ring
    · intro p q
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (PadicInnerProductSpace.norm_padicInner_le (K := K) p.1 q.1).trans <|
          mul_le_mul (le_max_left ‖p.1‖ ‖p.2‖) (le_max_left ‖q.1‖ ‖q.2‖)
            (norm_nonneg _) (norm_nonneg p)
      · exact (PadicInnerProductSpace.norm_padicInner_le (K := K) p.2 q.2).trans <|
          mul_le_mul (le_max_right ‖p.1‖ ‖p.2‖) (le_max_right ‖q.1‖ ‖q.2‖)
            (norm_nonneg _) (norm_nonneg p)

@[simp, grind =]
theorem padicInner_prod_apply [PadicInnerProductSpace K X] [PadicInnerProductSpace K Y]
    (p q : X × Y) :
    padicInner K p q = padicInner K p.1 q.1 + padicInner K p.2 q.2 :=
  rfl

/-- The binary product `X × Y` of two complete non-Archimedean inner product spaces over a complete
ultrametric normed field `K` is a $p$-adic Hilbert space. -/
theorem isPadicHilbertSpace_prod (K X Y : Type*) [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [CompleteSpace X] [PadicInnerProductSpace K X] [NormedAddCommGroup Y] [IsUltrametricDist Y]
    [NormedSpace K Y] [CompleteSpace Y] [PadicInnerProductSpace K Y] :
    IsPadicHilbertSpace K (X × Y) :=
  PadicInnerProductSpace.isPadicHilbertSpace K (X × Y)

/-- Finite direct sum `ι → X` of a non-Archimedean inner product space `X` over a finite index type
`ι`, equipped with the supremum norm and coordinatewise sum inner product
`∑ i : ι, padicInner K (x i) (y i)`. Assigned low priority so `instPadicInnerProductSpacePi` is
selected directly on `ι → K`, where both instances are definitionally equal. -/
instance (priority := low) instPadicInnerProductSpacePiOfSpace {ι : Type*} [Fintype ι]
    [PadicInnerProductSpace K X] :
    PadicInnerProductSpace K (ι → X) where
  padicInner x y := ∑ i : ι, padicInner K (x i) (y i)
  isPadicInnerProduct_padicInner := by
    refine ⟨‹IsUltrametricDist K›, inferInstance, ?_, ?_, ?_, ?_⟩
    · intro x hx
      classical
      funext i
      refine PadicInnerProductSpace.eq_zero_of_forall_padicInner_eq_zero_left (K := K) fun z ↦ ?_
      have h : ∑ j : ι, padicInner K (x j) ((Pi.single i z : ι → X) j) = 0 := hx (Pi.single i z)
      rwa [Finset.sum_eq_single i
        (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, PadicInnerProductSpace.padicInner_zero_right])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same] at h
    · intro x y
      exact Finset.sum_congr rfl fun i _ ↦ PadicInnerProductSpace.padicInner_symm (x i) (y i)
    · intro α x y z
      dsimp only
      simp only [Pi.add_apply, Pi.smul_apply, PadicInnerProductSpace.padicInner_add_left,
        PadicInnerProductSpace.padicInner_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum]
    · intro x y
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (norm_nonneg x) (norm_nonneg y)) fun i _ ↦ ?_
      exact (PadicInnerProductSpace.norm_padicInner_le (K := K) (x i) (y i)).trans <|
        mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg x)

/-- Unfolding formula for the non-Archimedean inner product on a finite direct sum `ι → X`. -/
theorem padicInner_piOfSpace_apply {ι : Type*} [Fintype ι] [PadicInnerProductSpace K X]
    (x y : ι → X) :
    padicInner K x y = ∑ i : ι, padicInner K (x i) (y i) :=
  rfl

/-- Coordinate vector pairing on the left in a finite direct sum `ι → X`. -/
theorem padicInner_pi_single_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    [PadicInnerProductSpace K X] (i : ι) (v : X) (y : ι → X) :
    padicInner K (Pi.single i v) y = padicInner K v (y i) := by
  rw [padicInner_piOfSpace_apply, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, PadicInnerProductSpace.padicInner_zero_left])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same]

/-- Coordinate vector pairing on the right in a finite direct sum `ι → X`. -/
theorem padicInner_pi_single_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    [PadicInnerProductSpace K X] (x : ι → X) (i : ι) (v : X) :
    padicInner K x (Pi.single i v) = padicInner K (x i) v := by
  rw [padicInner_piOfSpace_apply, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, PadicInnerProductSpace.padicInner_zero_right])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same]

/-- A finite direct sum `ι → X` of a complete non-Archimedean inner product space `X` over a
complete ultrametric normed field `K` is a $p$-adic Hilbert space. -/
theorem isPadicHilbertSpace_pi_of_space (K X ι : Type*) [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [CompleteSpace X] [PadicInnerProductSpace K X] [Fintype ι] :
    IsPadicHilbertSpace K (ι → X) :=
  @PadicInnerProductSpace.isPadicHilbertSpace K (ι → X) _ _ _ _ _ _ _
    instPadicInnerProductSpacePiOfSpace

end BaseAndFiniteSums

/-! ### Discrete `c₀`-direct sums `C₀(I, X)` and bilateral decay on `ℤ` -/

section C0DirectSum

variable {K X I : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [PadicInnerProductSpace K X] [TopologicalSpace I] [DiscreteTopology I]

/-- For any two null families `x, y ∈ C₀(I, X)` over a discrete index type `I`, the coordinatewise
inner products `i ↦ padicInner K (x i) (y i)` form an unconditionally summable family in `K`. -/
theorem PadicInnerProductSpace.summable_padicInner_zeroAtInfty (x y : C₀(I, X)) :
    Summable (fun i : I ↦ NormedSpace.padicInner K (x i) (y i)) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  refine squeeze_zero_norm (fun i ↦ (PadicInnerProductSpace.norm_padicInner_le (K := K) (x i)
    (y i)).trans (mul_le_mul_of_nonneg_left (ZeroAtInftyContinuousMap.norm_coe_le_norm y i)
      (norm_nonneg (x i)))) ?_
  simpa only [norm_zero, zero_mul] using x.tendsto_cofinite.norm.mul_const ‖y‖

/-- Discrete `c₀`-direct sum `C₀(I, X)` of a non-Archimedean inner product space `X` over a
discrete index type `I` and a complete ultrametric normed field `K`, equipped with the supremum
norm and unconditional series inner product `∑' i : I, padicInner K (x i) (y i)`. Assigned low
priority so `instPadicInnerProductSpaceC0` is selected directly on `C₀(I, K)`, where both
instances are definitionally equal. -/
noncomputable instance (priority := low) instPadicInnerProductSpaceC0OfSpace :
    PadicInnerProductSpace K C₀(I, X) where
  padicInner x y := ∑' i : I, padicInner K (x i) (y i)
  isPadicInnerProduct_padicInner := by
    refine ⟨‹IsUltrametricDist K›, inferInstance, ?_, ?_, ?_, ?_⟩
    · intro x hx
      classical
      ext i
      refine PadicInnerProductSpace.eq_zero_of_forall_padicInner_eq_zero_left (K := K) fun v ↦ ?_
      have h : ∑' j : I, padicInner K (x j) ((ZeroAtInftyContinuousMap.single i v : C₀(I, X)) j) =
          0 := hx (ZeroAtInftyContinuousMap.single i v)
      rwa [tsum_eq_single i
        (fun j hj ↦ by
          rw [ZeroAtInftyContinuousMap.single_eq_of_ne hj,
            PadicInnerProductSpace.padicInner_zero_right]),
        ZeroAtInftyContinuousMap.single_eq_same] at h
    · intro x y
      exact tsum_congr fun i ↦ PadicInnerProductSpace.padicInner_symm (x i) (y i)
    · intro α x y z
      dsimp only
      have hlin : (fun i : I ↦ padicInner K ((α • x + y) i) (z i)) =
          fun i : I ↦ α • padicInner K (x i) (z i) + padicInner K (y i) (z i) := by
        funext i
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
          PadicInnerProductSpace.padicInner_add_left, PadicInnerProductSpace.padicInner_smul_left,
          smul_eq_mul]
      rw [hlin, ((PadicInnerProductSpace.summable_padicInner_zeroAtInfty (K := K) x z).const_smul
        α).tsum_add (PadicInnerProductSpace.summable_padicInner_zeroAtInfty (K := K) y z),
        (PadicInnerProductSpace.summable_padicInner_zeroAtInfty (K := K) x z).tsum_const_smul α,
        smul_eq_mul]
    · intro x y
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
        (mul_nonneg (norm_nonneg x) (norm_nonneg y)) fun i ↦ ?_
      exact (PadicInnerProductSpace.norm_padicInner_le (K := K) (x i) (y i)).trans <|
        mul_le_mul (ZeroAtInftyContinuousMap.norm_coe_le_norm x i)
          (ZeroAtInftyContinuousMap.norm_coe_le_norm y i) (norm_nonneg _) (norm_nonneg x)

/-- Unfolding formula for the non-Archimedean inner product on `C₀(I, X)`. -/
theorem padicInner_c0OfSpace_apply (x y : C₀(I, X)) :
    padicInner K x y = ∑' i : I, padicInner K (x i) (y i) :=
  rfl

@[simp, grind =]
theorem padicInner_c0_single_left [DecidableEq I] (i : I) (v : X) (y : C₀(I, X)) :
    padicInner K (ZeroAtInftyContinuousMap.single i v) y = padicInner K v (y i) := by
  rw [padicInner_c0OfSpace_apply, tsum_eq_single i
    (fun j hj ↦ by
      rw [ZeroAtInftyContinuousMap.single_eq_of_ne hj,
        PadicInnerProductSpace.padicInner_zero_left]),
    ZeroAtInftyContinuousMap.single_eq_same]

@[simp, grind =]
theorem padicInner_c0_single_right [DecidableEq I] (x : C₀(I, X)) (i : I) (v : X) :
    padicInner K x (ZeroAtInftyContinuousMap.single i v) = padicInner K (x i) v := by
  rw [padicInner_c0OfSpace_apply, tsum_eq_single i
    (fun j hj ↦ by
      rw [ZeroAtInftyContinuousMap.single_eq_of_ne hj,
        PadicInnerProductSpace.padicInner_zero_right]),
    ZeroAtInftyContinuousMap.single_eq_same]

/-- A discrete `c₀`-direct sum `C₀(I, X)` of a complete non-Archimedean inner product space `X`
over a complete ultrametric normed field `K` is a $p$-adic Hilbert space. -/
theorem isPadicHilbertSpace_c0_of_space (K X I : Type*) [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [CompleteSpace X] [PadicInnerProductSpace K X] [TopologicalSpace I] [DiscreteTopology I] :
    IsPadicHilbertSpace K C₀(I, X) :=
  @PadicInnerProductSpace.isPadicHilbertSpace K C₀(I, X) _ _ _ _ _ _ _
    instPadicInnerProductSpaceC0OfSpace

end C0DirectSum

/-- On `ℤ`, cofinite norm decay `Tendsto (fun n ↦ ‖f n‖) cofinite (𝓝 0)` is equivalent to the
two-sided limit condition `lim_{|n| → ∞} ‖f n‖ = 0`. -/
theorem PadicInnerProductSpace.tendsto_norm_cofinite_int_iff {X : Type*}
    [SeminormedAddCommGroup X] {f : ℤ → X} :
    Tendsto (fun n : ℤ ↦ ‖f n‖) cofinite (𝓝 0) ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ n : ℤ, (M : ℤ) ≤ |n| → ‖f n‖ < ε := by
  rw [← tendsto_zero_iff_norm_tendsto_zero, NormedAddGroup.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    have hfin : {n : ℤ | ¬ ‖f n‖ < ε}.Finite := eventually_cofinite.mp (h ε hε)
    refine ⟨(hfin.toFinset.sup Int.natAbs) + 1, fun n hn ↦ ?_⟩
    by_contra hge
    have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hge
    have hle : n.natAbs ≤ hfin.toFinset.sup Int.natAbs := Finset.le_sup hmem
    have habs : (n.natAbs : ℤ) = |n| := Int.natCast_natAbs n
    omega
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    rw [eventually_cofinite]
    refine (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset fun n hn ↦ ?_
    have hlt : |n| < (M : ℤ) := not_le.mp fun hge ↦ hn (hM n hge)
    exact abs_lt.mp hlt |>.imp le_of_lt le_of_lt

end NormedSpace
