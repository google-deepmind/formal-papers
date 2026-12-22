module

public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The Cantor Dyadic Group: Filtration, Pontryagin–Fine Metric, and Normalized Haar Measure

This file develops the algebraic, metric-topological, and measure-theoretic foundations of the
Cantor dyadic group `CantorDyadicGroup` (`∏_{n ∈ ℕ} (ℤ / 2ℤ)`), consisting of binary sequences
`ℕ → ZMod 2` under coordinatewise addition modulo `2`.

We equip `CantorDyadicGroup` with the translation-invariant Pontryagin–Fine metric
`dist x y = ∑' i : ℕ, 2⁻¹ ^ (i + 1) * |(x i).val - (y i).val|` via `MetricSpace.replaceUniformity`,
ensuring that its induced uniformity and topology coincide definitionally with the pullback of the
product uniformity and Tychonoff product topology on `ℕ → ZMod 2` without typeclass diamonds. We
establish the decreasing filtration of clopen subgroups `dyadicSubgroup n`, cosets
`dyadicCoset n x`, reverse-binary enumerated cosets `dyadicEnumCoset n j`, dyadic shells
`dyadicSecondCoset n`, exact metric-coset characterizations and diameter formulas, the normalized
Haar probability measure `haar` with coset measure `2⁻ⁿ`, atomlessness (`NullSingletonClass haar`),
and the Hausdorff `1`-measure bounds `2⁻¹ ≤ μH[1] univ ≤ 1` yielding `dimH univ = 1`.

## Main declarations

* `CantorDyadicGroup`, `CantorDyadicGroup.toSeqAddEquiv`: the Cantor dyadic group of sequences
  `ℕ → ZMod 2` under coordinatewise addition modulo `2`, with its `DFunLike` and `AddCommGroup`
  structures and additive equivalence to `ℕ → ZMod 2`.
* `CantorDyadicGroup.pontryaginDist`, `CantorDyadicGroup.toSeqHomeomorph`,
  `CantorDyadicGroup.toSeqContinuousAddEquiv`: the Pontryagin–Fine metric, `MetricSpace` instance
  compatible with the product topology, topological additive group, compactness, completeness,
  total disconnectedness, and Borel `σ`-algebra.
* `CantorDyadicGroup.dyadicSubgroup`, `CantorDyadicGroup.dyadicCoset`,
  `CantorDyadicGroup.quotientDyadicSubgroupEquiv`: the strictly decreasing clopen filtration
  `G_n`, its cosets `K_n(x)`, and quotient isomorphism `G ⧸ G_n ≃+ (Fin n → ZMod 2)` of order `2^n`.
* `CantorDyadicGroup.dyadicEnumCoset`, `CantorDyadicGroup.dyadicFirstCoset`,
  `CantorDyadicGroup.dyadicSecondCoset`, `CantorDyadicGroup.firstNonzero`,
  `CantorDyadicGroup.existsUnique_mem_dyadicSecondCoset`: reverse-binary coset enumeration and the
  disjoint dyadic shell decomposition of `G \ {0}`.
* `CantorDyadicGroup.mem_dyadicCoset_of_dist_lt`, `CantorDyadicGroup.dist_le_of_mem_dyadicCoset`,
  `CantorDyadicGroup.dist_lt_iff_mem_dyadicCoset`,
  `CantorDyadicGroup.not_forall_dist_lt_iff_mem_dyadicCoset`,
  `CantorDyadicGroup.diam_dyadicCoset`, `CantorDyadicGroup.ediam_dyadicCoset`: exact metric-coset
  relations, sharpness counterexample at distance `2⁻ⁿ`, and coset diameter `2⁻ⁿ`.
* `CantorDyadicGroup.haar`, `CantorDyadicGroup.haar_dyadicCoset`,
  `CantorDyadicGroup.hausdorffMeasure_one_univ_le_one`,
  `CantorDyadicGroup.half_le_hausdorffMeasure_one_univ`, `CantorDyadicGroup.dimH_univ`: normalized
  atomless Haar probability measure, exact coset masses, `1`-dimensional Hausdorff measure bounds,
  and `dimH univ = 1`.

## References

* Valentin Skvortsov, *Analogues of $s$-potential and $s$-energy of mass distribution on Cantor
  dyadic group and their relation to Hausdorff dimension*, arXiv:2509.12054 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Uniformity

/-- The Cantor dyadic group `∏_{n ∈ ℕ} (ℤ / 2ℤ)` of binary sequences under coordinatewise
addition modulo `2`, equipped with the Pontryagin–Fine translation-invariant metric and
Borel `σ`-algebra. -/
structure CantorDyadicGroup where
  /-- Constructs an element of the Cantor dyadic group from its sequence of coordinates in
  `ZMod 2`. -/
  ofSeq ::
  /-- The underlying coordinate sequence `ℕ → ZMod 2`. -/
  toSeq : ℕ → ZMod 2

namespace CantorDyadicGroup

/-! ### 1. Carrier and Algebraic Structure -/

/-- Elements of `CantorDyadicGroup` coerce to coordinate sequences `ℕ → ZMod 2`. -/
instance instDFunLike : DFunLike CantorDyadicGroup ℕ (fun _ ↦ ZMod 2) where
  coe := CantorDyadicGroup.toSeq
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

@[simp, grind =] theorem toSeq_eq_coe (x : CantorDyadicGroup) : x.toSeq = x := rfl

@[simp, grind =] theorem ofSeq_apply (s : ℕ → ZMod 2) (i : ℕ) : ofSeq s i = s i := rfl

@[simp] theorem eta (x : CantorDyadicGroup) : ofSeq x = x := rfl

/-- Two elements of `CantorDyadicGroup` are equal if they agree at every coordinate. -/
@[ext] theorem ext {x y : CantorDyadicGroup} (h : ∀ i, x i = y i) : x = y := DFunLike.ext x y h

/-- Coordinatewise zero sequence in `CantorDyadicGroup`. -/
instance instZero : Zero CantorDyadicGroup := ⟨ofSeq 0⟩

/-- Coordinatewise addition modulo `2` in `CantorDyadicGroup`. -/
instance instAdd : Add CantorDyadicGroup := ⟨fun x y ↦ ofSeq (x + y)⟩

/-- Coordinatewise negation in `CantorDyadicGroup`. -/
instance instNeg : Neg CantorDyadicGroup := ⟨fun x ↦ ofSeq (-x)⟩

/-- Coordinatewise subtraction in `CantorDyadicGroup`. -/
instance instSub : Sub CantorDyadicGroup := ⟨fun x y ↦ ofSeq (x - y)⟩

/-- Coordinatewise natural scalar multiplication in `CantorDyadicGroup`. -/
instance instSMulNat : SMul ℕ CantorDyadicGroup := ⟨fun n x ↦ ofSeq (n • (x : ℕ → ZMod 2))⟩

/-- Coordinatewise integer scalar multiplication in `CantorDyadicGroup`. -/
instance instSMulInt : SMul ℤ CantorDyadicGroup := ⟨fun n x ↦ ofSeq (n • (x : ℕ → ZMod 2))⟩

@[simp, grind =] theorem zero_apply (i : ℕ) : (0 : CantorDyadicGroup) i = 0 := rfl

@[simp, grind =] theorem add_apply (x y : CantorDyadicGroup) (i : ℕ) : (x + y) i = x i + y i := rfl

theorem neg_apply (x : CantorDyadicGroup) (i : ℕ) : (-x) i = -x i := rfl

@[simp, grind =] theorem sub_apply (x y : CantorDyadicGroup) (i : ℕ) : (x - y) i = x i - y i := rfl

/-- Coordinatewise `AddCommGroup` structure on `CantorDyadicGroup`. -/
instance instAddCommGroup : AddCommGroup CantorDyadicGroup :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

private theorem zmod2_ne_zero_iff_eq_one {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

/-- Every element of `CantorDyadicGroup` is its own additive inverse. -/
@[simp, grind =] theorem neg_eq_self (x : CantorDyadicGroup) : -x = x := by
  ext i; rcases zmod2_eq_zero_or_one (x i) with h | h <;> rw [neg_apply, h] <;> decide

/-- Every element of `CantorDyadicGroup` has order at most `2`. -/
@[simp, grind =] theorem add_self (x : CantorDyadicGroup) : x + x = 0 := by
  ext i; rcases zmod2_eq_zero_or_one (x i) with h | h <;> rw [add_apply, zero_apply, h] <;> decide

/-- Subtraction in `CantorDyadicGroup` coincides with addition. -/
theorem sub_eq_add (x y : CantorDyadicGroup) : x - y = x + y := by rw [sub_eq_add_neg, neg_eq_self]

/-- The additive group isomorphism between `CantorDyadicGroup` and `ℕ → ZMod 2`. -/
def toSeqAddEquiv : CantorDyadicGroup ≃+ (ℕ → ZMod 2) where
  toFun x := x; invFun := ofSeq; left_inv := eta; right_inv _ := rfl; map_add' _ _ := rfl

@[simp, grind =]
theorem toSeqAddEquiv_apply (x : CantorDyadicGroup) (i : ℕ) : toSeqAddEquiv x i = x i := rfl

@[simp, grind =]
theorem toSeqAddEquiv_symm_apply (s : ℕ → ZMod 2) : toSeqAddEquiv.symm s = ofSeq s := rfl

/-- `CantorDyadicGroup` is inhabited by the zero sequence. -/
instance instInhabited : Inhabited CantorDyadicGroup := ⟨0⟩

/-- `CantorDyadicGroup` is nontrivial, as `0` and the constant-`1` sequence differ at index `0`. -/
instance instNontrivial : Nontrivial CantorDyadicGroup :=
  ⟨⟨0, ofSeq (fun _ ↦ 1), fun h ↦ by simpa using congrArg (fun x : CantorDyadicGroup ↦ x 0) h⟩⟩

/-- `CantorDyadicGroup` is infinite, being in bijection with `ℕ → ZMod 2`. -/
instance instInfinite : Infinite CantorDyadicGroup :=
  Infinite.of_surjective toSeqAddEquiv toSeqAddEquiv.surjective

/-! ### 2. Pontryagin–Fine Metric and Topology -/

/-- For `a, b : ZMod 2`, `|(a.val : ℝ) - (b.val : ℝ)|` is `0` if `a = b` and `1` otherwise. -/
theorem abs_val_sub_eq_ite (a b : ZMod 2) :
    |((a : ZMod 2).val : ℝ) - ((b : ZMod 2).val : ℝ)| = if a = b then 0 else 1 := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    norm_num [hv0, hv1, show ((0 : ZMod 2) = 1) ↔ False by decide,
      show ((1 : ZMod 2) = 0) ↔ False by decide]

/-- For `a, b : ZMod 2`, `|(a.val : ℝ) - (b.val : ℝ)|` equals `((a - b).val : ℝ)`. -/
theorem abs_val_sub_eq_val_sub (a b : ZMod 2) :
    |((a : ZMod 2).val : ℝ) - ((b : ZMod 2).val : ℝ)| = (((a - b).val : ℕ) : ℝ) := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hs01 : ((0 : ZMod 2) - 1).val = 1 := rfl
  have hs10 : ((1 : ZMod 2) - 0).val = 1 := rfl
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num [hv0, hv1, hs01, hs10]

private theorem abs_val_sub_of_ne {a b : ZMod 2} (h : a ≠ b) :
    |((a : ZMod 2).val : ℝ) - ((b : ZMod 2).val : ℝ)| = 1 := by
  rw [abs_val_sub_eq_ite]; split_ifs with hab
  · exact absurd hab h
  · rfl

private theorem abs_val_sub_le_one (a b : ZMod 2) :
    |((a : ZMod 2).val : ℝ) - ((b : ZMod 2).val : ℝ)| ≤ 1 := by
  rw [abs_val_sub_eq_ite]; split_ifs <;> norm_num

private theorem summable_two_inv_pow_succ : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) :=
  (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective (add_left_injective 1)

private theorem summable_two_inv_pow_add_succ (n : ℕ) :
    Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + n + 1)) := by
  have h : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + n + 1)) =
      fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ (k + 1) := funext fun _ ↦ by ring
  rw [h]; exact summable_two_inv_pow_succ.mul_left _

private theorem tsum_two_inv_pow_succ : (∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1)) = 1 := by
  have h : (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) = fun i : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ i :=
    funext fun _ ↦ by ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num

private theorem tsum_two_inv_pow_add_succ (n : ℕ) :
    (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + n + 1)) = (2 : ℝ)⁻¹ ^ n := by
  have h : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + n + 1)) =
      fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ (k + 1) := funext fun _ ↦ by ring
  rw [h, tsum_mul_left, tsum_two_inv_pow_succ, mul_one]

/-- The Pontryagin–Fine distance `∑' i : ℕ, 2⁻¹ ^ (i + 1) * |(x i).val - (y i).val|` on
`CantorDyadicGroup`. -/
noncomputable def pontryaginDist (x y : CantorDyadicGroup) : ℝ :=
  ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) * |((x i).val : ℝ) - ((y i).val : ℝ)|

theorem pontryaginDist_def (x y : CantorDyadicGroup) :
    pontryaginDist x y =
      ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) * |((x i).val : ℝ) - ((y i).val : ℝ)| := rfl

/-- The coordinatewise series defining `pontryaginDist x y` is summable. -/
theorem summable_pontryaginDist_term (x y : CantorDyadicGroup) :
    Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1) * |((x i).val : ℝ) - ((y i).val : ℝ)|) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun i ↦ mul_le_of_le_one_right (by positivity) (abs_val_sub_le_one (x i) (y i)))
    summable_two_inv_pow_succ

/-- Expression of `pontryaginDist x y` via coordinate differences `x i - y i` in `ZMod 2`. -/
theorem pontryaginDist_eq_tsum_val_sub (x y : CantorDyadicGroup) :
    pontryaginDist x y = ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) * (((x i - y i).val : ℕ) : ℝ) := by
  simp_rw [pontryaginDist_def, abs_val_sub_eq_val_sub]

@[simp] theorem pontryaginDist_self (x : CantorDyadicGroup) : pontryaginDist x x = 0 := by
  simp [pontryaginDist_def]

/-- Symmetry of the Pontryagin–Fine distance. -/
theorem pontryaginDist_comm (x y : CantorDyadicGroup) :
    pontryaginDist x y = pontryaginDist y x := by simp_rw [pontryaginDist_def, abs_sub_comm]

/-- Nonnegativity of the Pontryagin–Fine distance. -/
theorem pontryaginDist_nonneg (x y : CantorDyadicGroup) : 0 ≤ pontryaginDist x y :=
  tsum_nonneg fun _ ↦ by positivity

private theorem pontryaginDist_eq_tsum_add_of_forall_lt {n : ℕ} {x y : CantorDyadicGroup}
    (h : ∀ i < n, x i = y i) :
    pontryaginDist x y =
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + n + 1) * |((x (k + n)).val : ℝ) - ((y (k + n)).val : ℝ)| := by
  rw [pontryaginDist_def, ← (summable_pontryaginDist_term x y).sum_add_tsum_nat_add n]
  have hsum : (∑ i ∈ Finset.range n,
      (2 : ℝ)⁻¹ ^ (i + 1) * |((x i).val : ℝ) - ((y i).val : ℝ)|) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [h i (Finset.mem_range.mp hi)]
  rw [hsum, zero_add]

private theorem pontryaginDist_le_of_forall_lt {n : ℕ} {x y : CantorDyadicGroup}
    (h : ∀ i < n, x i = y i) : pontryaginDist x y ≤ (2 : ℝ)⁻¹ ^ n := by
  rw [pontryaginDist_eq_tsum_add_of_forall_lt h, ← tsum_two_inv_pow_add_succ n]
  exact ((summable_pontryaginDist_term x y).comp_injective (add_left_injective n)).tsum_le_tsum
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (abs_val_sub_le_one _ _))
    (summable_two_inv_pow_add_succ n)

private theorem forall_lt_of_pontryaginDist_lt {n : ℕ} {x y : CantorDyadicGroup}
    (h : pontryaginDist x y < (2 : ℝ)⁻¹ ^ n) : ∀ i < n, x i = y i := by
  intro i hi; by_contra hne
  have hterm : (2 : ℝ)⁻¹ ^ (i + 1) ≤ pontryaginDist x y := by
    have heq : (2 : ℝ)⁻¹ ^ (i + 1) =
        (2 : ℝ)⁻¹ ^ (i + 1) * |((x i).val : ℝ) - ((y i).val : ℝ)| := by
      rw [abs_val_sub_of_ne hne, mul_one]
    rw [heq, pontryaginDist_def]
    exact (summable_pontryaginDist_term x y).le_tsum i fun _ _ ↦ by positivity
  have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (i + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hi)
  linarith

/-- The Pontryagin–Fine distance is bounded above by `1`. -/
theorem pontryaginDist_le_one (x y : CantorDyadicGroup) : pontryaginDist x y ≤ 1 := by
  simpa using pontryaginDist_le_of_forall_lt (n := 0) (x := x) (y := y) (by simp)

/-- Triangle inequality for the Pontryagin–Fine distance. -/
theorem pontryaginDist_triangle (x y z : CantorDyadicGroup) :
    pontryaginDist x z ≤ pontryaginDist x y + pontryaginDist y z := by
  rw [pontryaginDist_def, pontryaginDist_def, pontryaginDist_def,
    ← (summable_pontryaginDist_term x y).tsum_add (summable_pontryaginDist_term y z)]
  refine (summable_pontryaginDist_term x z).tsum_le_tsum (fun i ↦ ?_)
    ((summable_pontryaginDist_term x y).add (summable_pontryaginDist_term y z))
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)

/-- `pontryaginDist x y` vanishes if and only if `x = y`. -/
@[simp] theorem pontryaginDist_eq_zero_iff {x y : CantorDyadicGroup} :
    pontryaginDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ext fun i ↦ ?_, fun h ↦ h ▸ pontryaginDist_self x⟩
  have hlt : pontryaginDist x y < (2 : ℝ)⁻¹ ^ (i + 1) := by rw [h]; positivity
  exact forall_lt_of_pontryaginDist_lt hlt i (Nat.lt_succ_self i)

/-- Right translation invariance of `pontryaginDist`. -/
@[simp] theorem pontryaginDist_add_right (x y z : CantorDyadicGroup) :
    pontryaginDist (x + z) (y + z) = pontryaginDist x y := by
  simp_rw [pontryaginDist_eq_tsum_val_sub, add_apply, add_sub_add_right_eq_sub]

/-- Left translation invariance of `pontryaginDist`. -/
@[simp] theorem pontryaginDist_add_left (z x y : CantorDyadicGroup) :
    pontryaginDist (z + x) (z + y) = pontryaginDist x y := by
  simpa only [add_comm z] using pontryaginDist_add_right x y z

/-- Distance from `0` to `x - y` equals `pontryaginDist x y`. -/
theorem pontryaginDist_sub_eq_dist_zero (x y : CantorDyadicGroup) :
    pontryaginDist (x - y) 0 = pontryaginDist x y := by
  simpa using (pontryaginDist_add_right (x - y) 0 y).symm

/-- The Pontryagin–Fine `MetricSpace` structure on `CantorDyadicGroup`, constructed via
`MetricSpace.replaceUniformity` so that the induced uniformity and topology agree definitionally
with the pullback product uniformity and topology along `CantorDyadicGroup.toSeq`. -/
noncomputable instance instMetricSpace : MetricSpace CantorDyadicGroup :=
  @MetricSpace.replaceUniformity CantorDyadicGroup
    (UniformSpace.comap CantorDyadicGroup.toSeq (@Pi.uniformSpace ℕ (fun _ ↦ ZMod 2) (fun _ ↦ ⊥)))
    { dist := pontryaginDist, dist_self := pontryaginDist_self,
      dist_comm := pontryaginDist_comm, dist_triangle := pontryaginDist_triangle,
      eq_of_dist_eq_zero := pontryaginDist_eq_zero_iff.mp }
    (by
      let mAux : MetricSpace CantorDyadicGroup :=
        { dist := pontryaginDist, dist_self := pontryaginDist_self,
          dist_comm := pontryaginDist_comm, dist_triangle := pontryaginDist_triangle,
          eq_of_dist_eq_zero := pontryaginDist_eq_zero_iff.mp }
      rw [@uniformity_comap _ _ (@Pi.uniformSpace ℕ (fun _ ↦ ZMod 2) (fun _ ↦ ⊥))
        CantorDyadicGroup.toSeq, @Pi.uniformity ℕ (fun _ ↦ ZMod 2) (fun _ ↦ ⊥), Filter.comap_iInf]
      have hmetric : 𝓤[mAux.toUniformSpace] =
          ⨅ ε > 0, 𝓟 {p : CantorDyadicGroup × CantorDyadicGroup | pontryaginDist p.1 p.2 < ε} :=
        (@Metric.uniformity_basis_dist CantorDyadicGroup mAux.toPseudoMetricSpace).eq_biInf
      change (⨅ i : ℕ, Filter.comap (Prod.map CantorDyadicGroup.toSeq CantorDyadicGroup.toSeq)
          (Filter.comap (fun a : (ℕ → ZMod 2) × (ℕ → ZMod 2) ↦ (a.1 i, a.2 i))
            (𝓟 SetRel.id))) = 𝓤[mAux.toUniformSpace]
      rw [hmetric]; simp only [Filter.comap_principal]
      apply le_antisymm
      · simp only [le_iInf_iff, le_principal_iff]; intro ε hε
        obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ n < ε := exists_pow_lt_of_lt_one hε (by norm_num)
        refine @mem_iInf_of_iInter _ _ _ _ _ (Finset.range n).finite_toSet
          (fun i ↦ {p : CantorDyadicGroup × CantorDyadicGroup | p.1 i = p.2 i}) ?_ ?_
        · intro i; rw [mem_principal]; rintro ⟨x, y⟩ (hxy : x i = y i); exact hxy
        · rintro ⟨x, y⟩ hxy
          simp only [Finset.mem_coe, Finset.mem_range, iInter_coe_set, mem_iInter,
            Set.mem_ofPred_eq] at hxy
          exact (pontryaginDist_le_of_forall_lt hxy).trans_lt hn
      · simp only [le_iInf_iff]; intro i
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (i + 1) := by positivity
        refine (iInf₂_le ((2 : ℝ)⁻¹ ^ (i + 1)) hpos).trans (principal_mono.mpr ?_)
        rintro ⟨x, y⟩ (hxy : pontryaginDist x y < (2 : ℝ)⁻¹ ^ (i + 1))
        exact forall_lt_of_pontryaginDist_lt hxy i (Nat.lt_succ_self i))

/-- The metric distance on `CantorDyadicGroup` equals `pontryaginDist`. -/
theorem dist_eq_pontryaginDist (x y : CantorDyadicGroup) : dist x y = pontryaginDist x y := rfl

/-- Explicit series formula for the Pontryagin–Fine metric on `CantorDyadicGroup`. -/
theorem dist_eq (x y : CantorDyadicGroup) :
    dist x y = ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) * |((x i).val : ℝ) - ((y i).val : ℝ)| := rfl

/-- Right translation invariance of `dist` on `CantorDyadicGroup`. -/
theorem dist_add_right (x y z : CantorDyadicGroup) : dist (x + z) (y + z) = dist x y :=
  pontryaginDist_add_right x y z

/-- Left translation invariance of `dist` on `CantorDyadicGroup`. -/
theorem dist_add_left (z x y : CantorDyadicGroup) : dist (z + x) (z + y) = dist x y :=
  pontryaginDist_add_left z x y

/-- Distance from `x` to `x + y` equals `dist 0 y`. -/
@[simp] theorem dist_self_add (x y : CantorDyadicGroup) : dist x (x + y) = dist 0 y := by
  simpa using dist_add_left x 0 y

/-- Translation identity `dist x y = dist (x - y) 0` on `CantorDyadicGroup`. -/
theorem dist_eq_dist_sub_zero (x y : CantorDyadicGroup) : dist x y = dist (x - y) 0 :=
  (pontryaginDist_sub_eq_dist_zero x y).symm

/-- `CantorDyadicGroup` acts on itself by isometries via addition. -/
instance instIsIsometricVAdd : IsIsometricVAdd CantorDyadicGroup CantorDyadicGroup :=
  ⟨fun c ↦ Isometry.of_dist_eq fun x y ↦ dist_add_left c x y⟩

/-- The homeomorphism between `CantorDyadicGroup` and the product space `ℕ → ZMod 2`. -/
noncomputable def toSeqHomeomorph : CantorDyadicGroup ≃ₜ (ℕ → ZMod 2) where
  toEquiv := toSeqAddEquiv.toEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr
    (show Continuous (CantorDyadicGroup.toSeq ∘ ofSeq) from continuous_id)

@[simp, grind =]
theorem toSeqHomeomorph_apply (x : CantorDyadicGroup) (i : ℕ) : toSeqHomeomorph x i = x i := rfl

@[simp, grind =]
theorem toSeqHomeomorph_symm_apply (s : ℕ → ZMod 2) : toSeqHomeomorph.symm s = ofSeq s := rfl

/-- The topological group isomorphism between `CantorDyadicGroup` and `ℕ → ZMod 2`. -/
noncomputable def toSeqContinuousAddEquiv : CantorDyadicGroup ≃ₜ+ (ℕ → ZMod 2) :=
  toSeqAddEquiv.toContinuousAddEquiv fun s ↦ toSeqHomeomorph.isOpen_preimage (s := s)

@[simp, grind =] theorem toSeqContinuousAddEquiv_apply (x : CantorDyadicGroup) (i : ℕ) :
    toSeqContinuousAddEquiv x i = x i := rfl

@[simp, grind =] theorem toSeqContinuousAddEquiv_symm_apply (s : ℕ → ZMod 2) :
    toSeqContinuousAddEquiv.symm s = ofSeq s := rfl

/-- Coordinate evaluation `x ↦ x i` on `CantorDyadicGroup` is continuous. -/
@[fun_prop] theorem continuous_apply (i : ℕ) : Continuous (fun x : CantorDyadicGroup ↦ x i) :=
  (_root_.continuous_apply i).comp continuous_induced_dom

/-- `CantorDyadicGroup` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup CantorDyadicGroup where
  continuous_add := continuous_induced_rng.mpr
    (show Continuous (CantorDyadicGroup.toSeq ∘
        fun p : CantorDyadicGroup × CantorDyadicGroup ↦ p.1 + p.2) from
      continuous_add.comp (continuous_induced_dom.prodMap continuous_induced_dom))
  continuous_neg := continuous_id.congr fun x ↦ (neg_eq_self x).symm

/-- `CantorDyadicGroup` is compact by Tychonoff's theorem transferred along `toSeqHomeomorph`. -/
instance instCompactSpace : CompactSpace CantorDyadicGroup := toSeqHomeomorph.symm.compactSpace

/-- `CantorDyadicGroup` is complete as a compact metric space. -/
instance instCompleteSpace : CompleteSpace CantorDyadicGroup := complete_of_compact

/-- `CantorDyadicGroup` is totally disconnected, being homeomorphic to `ℕ → ZMod 2`. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace CantorDyadicGroup :=
  toSeqHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- Borel measurable space on `CantorDyadicGroup`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace CantorDyadicGroup :=
  borel CantorDyadicGroup

/-- `CantorDyadicGroup` is a `BorelSpace`. -/
instance instBorelSpace : BorelSpace CantorDyadicGroup := ⟨rfl⟩

/-- Coordinate evaluation `x ↦ x i` on `CantorDyadicGroup` is Borel measurable. -/
@[fun_prop] theorem measurable_apply (i : ℕ) : Measurable (fun x : CantorDyadicGroup ↦ x i) :=
  (continuous_apply i).measurable

/-! ### 3. Filtration Subgroups, Cosets, Quotients, and Dyadic Shells
-/

/-- The `n`-th filtration subgroup `G_n = {x | ∀ i < n, x i = 0}` of `CantorDyadicGroup`. -/
def dyadicSubgroup (n : ℕ) : AddSubgroup CantorDyadicGroup where
  carrier := {x | ∀ i < n, x i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  neg_mem' {x} hx i hi := by simpa using hx i hi

@[simp, grind =] theorem mem_dyadicSubgroup_iff {n : ℕ} {x : CantorDyadicGroup} :
    x ∈ dyadicSubgroup n ↔ ∀ i < n, x i = 0 := Iff.rfl

/-- At level `0`, `dyadicSubgroup 0` is the whole group `⊤`. -/
@[simp] theorem dyadicSubgroup_zero : dyadicSubgroup 0 = ⊤ := by ext x; simp

/-- The filtration `n ↦ dyadicSubgroup n` is antitone. -/
theorem dyadicSubgroup_antitone : Antitone dyadicSubgroup :=
  fun _ _ hmn _ hx i hi ↦ hx i (hi.trans_le hmn)

/-- The filtration `n ↦ dyadicSubgroup n` is strictly decreasing. -/
theorem dyadicSubgroup_strictAnti : StrictAnti dyadicSubgroup := by
  intro m n hmn; refine lt_of_le_not_ge (dyadicSubgroup_antitone hmn.le) fun hle ↦ ?_
  let x : CantorDyadicGroup := ofSeq fun i ↦ if i = m then 1 else 0
  have hx_m : x ∈ dyadicSubgroup m := fun i hi ↦ by simp [x, ne_of_lt hi]
  have hzero : x m = 0 := hle hx_m m hmn
  simp [x] at hzero

/-- Every filtration subgroup `dyadicSubgroup n` is open. -/
theorem isOpen_dyadicSubgroup (n : ℕ) : IsOpen (dyadicSubgroup n : Set CantorDyadicGroup) := by
  have hset : (dyadicSubgroup n : Set CantorDyadicGroup) =
      ⋂ i ∈ Finset.range n, (fun x : CantorDyadicGroup ↦ x i) ⁻¹' ({0} : Set (ZMod 2)) := by
    ext x; simp
  rw [hset]; exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete _).preimage (continuous_apply i)

/-- Every filtration subgroup `dyadicSubgroup n` is closed. -/
theorem isClosed_dyadicSubgroup (n : ℕ) : IsClosed (dyadicSubgroup n : Set CantorDyadicGroup) :=
  (dyadicSubgroup n).isClosed_of_isOpen (isOpen_dyadicSubgroup n)

/-- Every filtration subgroup `dyadicSubgroup n` is clopen. -/
theorem isClopen_dyadicSubgroup (n : ℕ) : IsClopen (dyadicSubgroup n : Set CantorDyadicGroup) :=
  ⟨isClosed_dyadicSubgroup n, isOpen_dyadicSubgroup n⟩

/-- Every filtration subgroup `dyadicSubgroup n` is Borel measurable. -/
theorem measurableSet_dyadicSubgroup (n : ℕ) :
    MeasurableSet (dyadicSubgroup n : Set CantorDyadicGroup) :=
  (isOpen_dyadicSubgroup n).measurableSet

/-- The `n`-th dyadic coset `K_n(x) = G_n + x` containing `x`, consisting of all elements whose
first `n` coordinates agree with `x`. -/
def dyadicCoset (n : ℕ) (x : CantorDyadicGroup) : Set CantorDyadicGroup :=
  {y | y - x ∈ dyadicSubgroup n}

theorem dyadicCoset_def (n : ℕ) (x : CantorDyadicGroup) :
    dyadicCoset n x = {y | y - x ∈ dyadicSubgroup n} := rfl

@[simp, grind =] theorem mem_dyadicCoset_iff {n : ℕ} {x y : CantorDyadicGroup} :
    y ∈ dyadicCoset n x ↔ ∀ i < n, y i = x i := by simp [dyadicCoset_def, sub_eq_zero]

/-- Every element belongs to its own level-`n` dyadic coset. -/
theorem self_mem_dyadicCoset (n : ℕ) (x : CantorDyadicGroup) : x ∈ dyadicCoset n x := by
  simp

/-- The coset `dyadicCoset n 0` at the origin equals the underlying set of `dyadicSubgroup n`. -/
theorem dyadicCoset_zero_right (n : ℕ) :
    dyadicCoset n 0 = (dyadicSubgroup n : Set CantorDyadicGroup) := by ext y; simp

@[simp] theorem dyadicCoset_zero_left (x : CantorDyadicGroup) : dyadicCoset 0 x = Set.univ := by
  ext y; simp

/-- `dyadicCoset n x` is the right translate `(· + x) '' dyadicSubgroup n`. -/
theorem dyadicCoset_eq_image_add (n : ℕ) (x : CantorDyadicGroup) :
    dyadicCoset n x = (fun z ↦ z + x) '' (dyadicSubgroup n : Set CantorDyadicGroup) := by
  ext y
  exact ⟨fun hy ↦ ⟨y - x, hy, sub_add_cancel y x⟩, by rintro ⟨z, hz, rfl⟩; simpa [dyadicCoset_def]⟩

/-- Two level-`n` cosets `dyadicCoset n x` and `dyadicCoset n y` coincide iff
`y ∈ dyadicCoset n x`. -/
theorem dyadicCoset_eq_iff {n : ℕ} {x y : CantorDyadicGroup} :
    dyadicCoset n x = dyadicCoset n y ↔ y ∈ dyadicCoset n x := by
  refine ⟨fun h ↦ h ▸ self_mem_dyadicCoset n y, fun hy ↦ Set.ext fun z ↦ ?_⟩
  simp only [mem_dyadicCoset_iff] at hy ⊢
  exact ⟨fun hz i hi ↦ (hz i hi).trans (hy i hi).symm,
    fun hz i hi ↦ (hz i hi).trans (hy i hi)⟩

/-- Any two cosets of level `n` are either disjoint or equal. -/
theorem disjoint_or_eq_dyadicCoset (n : ℕ) (x y : CantorDyadicGroup) :
    Disjoint (dyadicCoset n x) (dyadicCoset n y) ∨ dyadicCoset n x = dyadicCoset n y := by
  by_cases h : (dyadicCoset n x ∩ dyadicCoset n y).Nonempty
  · obtain ⟨z, hzx, hzy⟩ := h
    exact Or.inr (dyadicCoset_eq_iff.mpr (mem_dyadicCoset_iff.mpr fun i hi ↦
      (mem_dyadicCoset_iff.mp hzy i hi).symm.trans (mem_dyadicCoset_iff.mp hzx i hi)))
  · exact Or.inl (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))

/-- Every dyadic coset `dyadicCoset n x` is open. -/
theorem isOpen_dyadicCoset (n : ℕ) (x : CantorDyadicGroup) : IsOpen (dyadicCoset n x) :=
  (isOpen_dyadicSubgroup n).preimage (continuous_sub_right x)

/-- Every dyadic coset `dyadicCoset n x` is closed. -/
theorem isClosed_dyadicCoset (n : ℕ) (x : CantorDyadicGroup) : IsClosed (dyadicCoset n x) :=
  (isClosed_dyadicSubgroup n).preimage (continuous_sub_right x)

/-- Every dyadic coset `dyadicCoset n x` is clopen. -/
theorem isClopen_dyadicCoset (n : ℕ) (x : CantorDyadicGroup) : IsClopen (dyadicCoset n x) :=
  ⟨isClosed_dyadicCoset n x, isOpen_dyadicCoset n x⟩

/-- Every dyadic coset `dyadicCoset n x` is Borel measurable. -/
theorem measurableSet_dyadicCoset (n : ℕ) (x : CantorDyadicGroup) :
    MeasurableSet (dyadicCoset n x) := (isOpen_dyadicCoset n x).measurableSet

/-- For fixed `x`, the family `n ↦ dyadicCoset n x` is antitone. -/
theorem dyadicCoset_antitone (x : CantorDyadicGroup) : Antitone (fun n ↦ dyadicCoset n x) :=
  fun _ _ hmn _ hy i hi ↦ hy i (hi.trans_le hmn)

/-- Restriction homomorphism onto the first `n` coordinates `Fin n → ZMod 2`. -/
def prefixAddMonoidHom (n : ℕ) : CantorDyadicGroup →+ (Fin n → ZMod 2) where
  toFun x i := x i.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The quotient group `CantorDyadicGroup ⧸ dyadicSubgroup n` is additively isomorphic to the
finite prefix group `Fin n → ZMod 2`. -/
def quotientDyadicSubgroupEquiv (n : ℕ) :
    (CantorDyadicGroup ⧸ dyadicSubgroup n) ≃+ (Fin n → ZMod 2) where
  toFun := QuotientAddGroup.lift (dyadicSubgroup n) (prefixAddMonoidHom n)
    (fun _ hx ↦ funext fun ⟨i, hi⟩ ↦ hx i hi)
  invFun v := QuotientAddGroup.mk (ofSeq fun i ↦ if h : i < n then v ⟨i, h⟩ else 0)
  left_inv := by
    intro q; induction q using QuotientAddGroup.induction_on with | H x =>
    apply QuotientAddGroup.eq.mpr; rw [mem_dyadicSubgroup_iff]; intro i hi
    simp only [neg_eq_self, add_apply, ofSeq_apply, hi, ↓reduceDIte, prefixAddMonoidHom]
    exact congrArg (fun z : CantorDyadicGroup ↦ z i) (add_self x)
  right_inv v := by ext ⟨i, hi⟩; simp [prefixAddMonoidHom, hi]
  map_add' := map_add _

@[simp] theorem quotientDyadicSubgroupEquiv_mk (n : ℕ) (x : CantorDyadicGroup) (i : Fin n) :
    quotientDyadicSubgroupEquiv n (QuotientAddGroup.mk x) i = x i.val := rfl

/-- Finite type structure on the quotient `CantorDyadicGroup ⧸ dyadicSubgroup n`. -/
instance instFintypeQuotientDyadicSubgroup (n : ℕ) :
    Fintype (CantorDyadicGroup ⧸ dyadicSubgroup n) :=
  Fintype.ofEquiv (Fin n → ZMod 2) (quotientDyadicSubgroupEquiv n).symm.toEquiv

/-- The quotient group `CantorDyadicGroup ⧸ dyadicSubgroup n` has cardinality `2 ^ n`. -/
theorem natCard_quotient_dyadicSubgroup (n : ℕ) :
    Nat.card (CantorDyadicGroup ⧸ dyadicSubgroup n) = 2 ^ n := by
  rw [Nat.card_congr (quotientDyadicSubgroupEquiv n).toEquiv]; simp

/-- The `j`-th enumerated level-`n` dyadic coset (`j : Fin (2 ^ n)`), consisting of sequences whose
first `n` coordinates match the reverse-ordered binary digits `j.val.testBit (n - 1 - i)`. -/
def dyadicEnumCoset (n : ℕ) (j : Fin (2 ^ n)) : Set CantorDyadicGroup :=
  {x | ∀ i, i < n → x i = if j.val.testBit (n - 1 - i) then 1 else 0}

theorem dyadicEnumCoset_def (n : ℕ) (j : Fin (2 ^ n)) :
    dyadicEnumCoset n j =
      {x | ∀ i, i < n → x i = if j.val.testBit (n - 1 - i) then 1 else 0} := rfl

@[simp, grind =] theorem mem_dyadicEnumCoset_iff {n : ℕ} {j : Fin (2 ^ n)} {x : CantorDyadicGroup} :
    x ∈ dyadicEnumCoset n j ↔
      ∀ i < n, x i = if j.val.testBit (n - 1 - i) then 1 else 0 := Iff.rfl

/-- Canonical representative of `dyadicEnumCoset n j`, supported on `{0, …, n - 1}`. -/
def dyadicEnumRep (n : ℕ) (j : Fin (2 ^ n)) : CantorDyadicGroup :=
  ofSeq fun i ↦ if i < n then (if j.val.testBit (n - 1 - i) then 1 else 0) else 0

theorem dyadicEnumRep_def (n : ℕ) (j : Fin (2 ^ n)) :
    dyadicEnumRep n j =
      ofSeq fun i ↦ if i < n then (if j.val.testBit (n - 1 - i) then 1 else 0) else 0 := rfl

/-- Each enumerated coset `dyadicEnumCoset n j` equals the dyadic coset of `dyadicEnumRep n j`. -/
theorem dyadicEnumCoset_eq_dyadicCoset (n : ℕ) (j : Fin (2 ^ n)) :
    dyadicEnumCoset n j = dyadicCoset n (dyadicEnumRep n j) := by
  ext x; simp only [mem_dyadicEnumCoset_iff, mem_dyadicCoset_iff, dyadicEnumRep_def, ofSeq_apply]
  exact forall₂_congr fun i hi ↦ by simp [hi]

/-- Every enumerated set `dyadicEnumCoset n j` is a level-`n` coset `dyadicCoset n x`. -/
theorem exists_dyadicCoset_eq_dyadicEnumCoset (n : ℕ) (j : Fin (2 ^ n)) :
    ∃ x : CantorDyadicGroup, dyadicEnumCoset n j = dyadicCoset n x :=
  ⟨dyadicEnumRep n j, dyadicEnumCoset_eq_dyadicCoset n j⟩

/-- Distinct indices in `Fin (2 ^ n)` yield disjoint cosets `dyadicEnumCoset n j`. -/
theorem pairwise_disjoint_dyadicEnumCoset (n : ℕ) :
    Pairwise (fun j k : Fin (2 ^ n) ↦ Disjoint (dyadicEnumCoset n j) (dyadicEnumCoset n k)) := by
  intro j k hjk; rw [disjoint_left]; intro x hxj hxk
  apply hjk; ext; apply Nat.eq_of_testBit_eq; intro m
  rcases lt_or_ge m n with hm | hm
  · have hi : n - 1 - m < n := by omega
    have hrev : n - 1 - (n - 1 - m) = m := by omega
    have heq : (if j.val.testBit m then (1 : ZMod 2) else 0) =
        (if k.val.testBit m then 1 else 0) := by
      have h1 := mem_dyadicEnumCoset_iff.mp hxj (n - 1 - m) hi
      have h2 := mem_dyadicEnumCoset_iff.mp hxk (n - 1 - m) hi
      rw [hrev] at h1 h2; exact h1.symm.trans h2
    cases hbj : j.val.testBit m <;> cases hbk : k.val.testBit m <;> simp_all
  · rw [Nat.testBit_lt_two_pow (j.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hm)),
      Nat.testBit_lt_two_pow (k.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hm))]

/-- The `2 ^ n` enumerated cosets `dyadicEnumCoset n j` partition `CantorDyadicGroup`. -/
theorem iUnion_dyadicEnumCoset (n : ℕ) :
    (⋃ j : Fin (2 ^ n), dyadicEnumCoset n j) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  induction n with
  | zero => exact ⟨⟨0, by positivity⟩, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨j₀, hj₀⟩ := ih
    let b : ℕ := (x m).val
    have hb : b < 2 := (x m).val_lt
    have hv : 2 * j₀.val + b < 2 ^ (m + 1) := by
      have := j₀.isLt; have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    refine ⟨⟨2 * j₀.val + b, hv⟩, fun i hi ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | him
    · simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
      rcases zmod2_eq_zero_or_one (x i) with hx0 | hx1
      · have hb0 : b = 0 := by simp [b, hx0]
        rw [hx0, hb0]; simp
      · have hb1 : b = 1 := by rw [show b = (x i).val from rfl, hx1]; rfl
        have hmod : (2 * j₀.val + 1) % 2 = 1 := by omega
        rw [hx1, hb1, hmod]; simp
    · have hshift : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
      have hdiv : (2 * j₀.val + b) / 2 = j₀.val := by omega
      rw [hshift, Nat.testBit_succ, hdiv]; exact hj₀ i him

/-- The first enumerated coset `K_n^1 = G_n` at level `n`. -/
def dyadicFirstCoset (n : ℕ) : Set CantorDyadicGroup := (dyadicSubgroup n : Set CantorDyadicGroup)

theorem dyadicFirstCoset_def (n : ℕ) :
    dyadicFirstCoset n = (dyadicSubgroup n : Set CantorDyadicGroup) := rfl

@[simp, grind =] theorem mem_dyadicFirstCoset_iff {n : ℕ} {x : CantorDyadicGroup} :
    x ∈ dyadicFirstCoset n ↔ ∀ i < n, x i = 0 := Iff.rfl

/-- `dyadicFirstCoset n` coincides with `dyadicEnumCoset n ⟨0, _⟩`. -/
theorem dyadicFirstCoset_eq_dyadicEnumCoset (n : ℕ) :
    dyadicFirstCoset n = dyadicEnumCoset n ⟨0, by positivity⟩ := by ext x; simp

/-- The second enumerated coset (dyadic shell) `K_n^2 = G_{n - 1} \ G_n` for `n ≥ 1`, and `∅` at
`n = 0`. -/
def dyadicSecondCoset (n : ℕ) : Set CantorDyadicGroup :=
  if n = 0 then ∅ else {x | (∀ i < n - 1, x i = 0) ∧ x (n - 1) = 1}

theorem dyadicSecondCoset_def (n : ℕ) :
    dyadicSecondCoset n =
      if n = 0 then ∅ else {x | (∀ i < n - 1, x i = 0) ∧ x (n - 1) = 1} := rfl

@[simp] theorem dyadicSecondCoset_zero : dyadicSecondCoset 0 = ∅ := rfl

/-- Membership characterization of `dyadicSecondCoset n` for `1 ≤ n`. -/
theorem mem_dyadicSecondCoset_iff {n : ℕ} (hn : 1 ≤ n) {x : CantorDyadicGroup} :
    x ∈ dyadicSecondCoset n ↔ (∀ i < n - 1, x i = 0) ∧ x (n - 1) = 1 := by
  have hn0 : n ≠ 0 := by omega
  simp [dyadicSecondCoset_def, hn0]

/-- For `1 ≤ n`, `dyadicSecondCoset n` coincides with `dyadicEnumCoset n ⟨1, _⟩`. -/
theorem dyadicSecondCoset_eq_dyadicEnumCoset {n : ℕ} (hn : 1 ≤ n) :
    dyadicSecondCoset n = dyadicEnumCoset n ⟨1, Nat.one_lt_two_pow (by omega)⟩ := by
  ext x; rw [mem_dyadicSecondCoset_iff hn, mem_dyadicEnumCoset_iff]
  constructor
  · rintro ⟨h0, h1⟩ i hi
    rcases eq_or_lt_of_le (show i ≤ n - 1 by omega) with rfl | hlt
    · simpa [Nat.sub_self] using h1
    · rw [show n - 1 - i = (n - 2 - i) + 1 by omega, Nat.testBit_succ]; simpa using h0 i hlt
  · intro h
    refine ⟨fun i hi ↦ ?_, by simpa [Nat.sub_self] using h (n - 1) (by omega)⟩
    have h1 := h i (by omega)
    rw [show n - 1 - i = (n - 2 - i) + 1 by omega, Nat.testBit_succ] at h1; simpa using h1

/-- `dyadicSecondCoset (m + 1)` is the shell `dyadicFirstCoset m \ dyadicFirstCoset (m + 1)`. -/
theorem dyadicSecondCoset_succ (m : ℕ) :
    dyadicSecondCoset (m + 1) = dyadicFirstCoset m \ dyadicFirstCoset (m + 1) := by
  ext x; rw [mem_dyadicSecondCoset_iff (Nat.le_add_left 1 m)]
  simp only [Nat.add_sub_cancel, Set.mem_sdiff, mem_dyadicFirstCoset_iff]
  refine ⟨fun ⟨h0, hm⟩ ↦ ⟨h0, fun hall ↦ (by decide : (1 : ZMod 2) ≠ 0)
      (hm ▸ hall m (Nat.lt_succ_self m))⟩,
    fun ⟨h0, hnot⟩ ↦ ⟨h0, zmod2_ne_zero_iff_eq_one.mp fun hxm ↦ hnot fun i hi ↦ ?_⟩⟩
  exact (eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim (fun h ↦ h ▸ hxm) (h0 i)

/-- For `1 ≤ n`, `dyadicSecondCoset n = dyadicFirstCoset (n - 1) \ dyadicFirstCoset n`. -/
theorem dyadicSecondCoset_eq_sdiff {n : ℕ} (hn : 1 ≤ n) :
    dyadicSecondCoset n = dyadicFirstCoset (n - 1) \ dyadicFirstCoset n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using dyadicSecondCoset_succ m

/-- `dyadicFirstCoset (n + 1)` and `dyadicSecondCoset (n + 1)` are disjoint. -/
theorem disjoint_dyadicFirstCoset_dyadicSecondCoset (n : ℕ) :
    Disjoint (dyadicFirstCoset (n + 1)) (dyadicSecondCoset (n + 1)) := by
  rw [dyadicSecondCoset_succ]; exact disjoint_sdiff_self_right

/-- Decomposition `dyadicFirstCoset n = dyadicFirstCoset (n + 1) ∪ dyadicSecondCoset (n + 1)`. -/
theorem dyadicFirstCoset_eq_union (n : ℕ) :
    dyadicFirstCoset n = dyadicFirstCoset (n + 1) ∪ dyadicSecondCoset (n + 1) := by
  have hsub : dyadicFirstCoset (n + 1) ⊆ dyadicFirstCoset n :=
    dyadicSubgroup_antitone (Nat.le_succ n)
  rw [dyadicSecondCoset_succ, Set.union_sdiff_cancel hsub]

/-- The intersection of all `dyadicFirstCoset n` (`n ≥ 0`) is `{0}`. -/
theorem iInter_dyadicFirstCoset : (⋂ n : ℕ, dyadicFirstCoset n) = {0} := by
  ext x; simp only [mem_iInter, mem_dyadicFirstCoset_iff, mem_singleton_iff]
  exact ⟨fun h ↦ ext fun i ↦ h (i + 1) i (Nat.lt_succ_self i), fun h _ _ _ ↦ by simp [h]⟩

/-- The intersection of `dyadicFirstCoset (n + 1)` over all `n : ℕ` is `{0}`. -/
theorem iInter_dyadicFirstCoset_succ : (⋂ n : ℕ, dyadicFirstCoset (n + 1)) = {0} := by
  ext x; simp only [mem_iInter, mem_dyadicFirstCoset_iff, mem_singleton_iff]
  exact ⟨fun h ↦ ext fun i ↦ h i i (Nat.lt_succ_self i), fun h _ _ _ ↦ by simp [h]⟩

/-- The dyadic shells `dyadicSecondCoset m` are pairwise disjoint across all `m : ℕ`. -/
theorem pairwise_disjoint_dyadicSecondCoset :
    Pairwise (fun m n : ℕ ↦ Disjoint (dyadicSecondCoset m) (dyadicSecondCoset n)) := by
  have hlt : ∀ {a b : ℕ}, a < b → Disjoint (dyadicSecondCoset a) (dyadicSecondCoset b) := by
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · rw [disjoint_left]; intro x hxa hxb
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      have hb1 : 1 ≤ b := le_trans ha1 hab.le
      have hx_one := ((mem_dyadicSecondCoset_iff ha1).mp hxa).2
      have hx_zero := ((mem_dyadicSecondCoset_iff hb1).mp hxb).1 (a - 1) (by omega)
      exact (by decide : (0 : ZMod 2) ≠ 1) (hx_zero ▸ hx_one)
  intro m n hmn
  rcases lt_trichotomy m n with h | rfl | h
  · exact hlt h
  · exact absurd rfl hmn
  · exact (hlt h).symm

/-- Index of the first nonzero coordinate of `x : CantorDyadicGroup`, equal to `0` at `x = 0`. -/
noncomputable def firstNonzero (x : CantorDyadicGroup) : ℕ :=
  PiNat.firstDiff (x : ℕ → ZMod 2) 0

theorem firstNonzero_def (x : CantorDyadicGroup) :
    firstNonzero x = PiNat.firstDiff (x : ℕ → ZMod 2) 0 := rfl

@[simp] theorem firstNonzero_zero : firstNonzero 0 = 0 := by
  have h0 : ((0 : CantorDyadicGroup) : ℕ → ZMod 2) = 0 := rfl
  simp [firstNonzero_def, h0, PiNat.firstDiff_def]

/-- Every coordinate strictly below `firstNonzero x` vanishes. -/
theorem apply_eq_zero_of_lt_firstNonzero {x : CantorDyadicGroup} {i : ℕ}
    (hi : i < firstNonzero x) : x i = 0 := PiNat.apply_eq_of_lt_firstDiff hi

/-- For `x ≠ 0`, the coordinate at `firstNonzero x` equals `1`. -/
theorem apply_firstNonzero_eq_one {x : CantorDyadicGroup} (hx : x ≠ 0) :
    x (firstNonzero x) = 1 :=
  zmod2_ne_zero_iff_eq_one.mp (PiNat.apply_firstDiff_ne fun h ↦ hx (DFunLike.ext' h))

/-- Every nonzero `x` belongs to `dyadicSecondCoset (firstNonzero x + 1)`. -/
theorem mem_dyadicSecondCoset_firstNonzero_succ {x : CantorDyadicGroup} (hx : x ≠ 0) :
    x ∈ dyadicSecondCoset (firstNonzero x + 1) := by
  rw [mem_dyadicSecondCoset_iff (Nat.le_add_left 1 _)]; simp only [Nat.add_sub_cancel]
  exact ⟨fun _ hi ↦ apply_eq_zero_of_lt_firstNonzero hi, apply_firstNonzero_eq_one hx⟩

/-- Every nonzero `x : CantorDyadicGroup` belongs to `dyadicSecondCoset n` for a unique `n ≥ 1`. -/
theorem existsUnique_mem_dyadicSecondCoset {x : CantorDyadicGroup} (hx : x ≠ 0) :
    ∃! n : ℕ, 1 ≤ n ∧ x ∈ dyadicSecondCoset n := by
  refine ⟨firstNonzero x + 1, ⟨Nat.le_add_left 1 _, mem_dyadicSecondCoset_firstNonzero_succ hx⟩, ?_⟩
  rintro n ⟨_, hxn⟩; by_contra hne
  exact disjoint_left.mp (pairwise_disjoint_dyadicSecondCoset hne) hxn
    (mem_dyadicSecondCoset_firstNonzero_succ hx)

/-- The complement of `{0}` in `CantorDyadicGroup` is the union of `dyadicSecondCoset (n + 1)`. -/
theorem compl_zero_eq_iUnion_dyadicSecondCoset :
    ({0} : Set CantorDyadicGroup)ᶜ = ⋃ n : ℕ, dyadicSecondCoset (n + 1) := by
  ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_iUnion]
  refine ⟨fun hx ↦ ⟨firstNonzero x, mem_dyadicSecondCoset_firstNonzero_succ hx⟩, ?_⟩
  rintro ⟨n, hxn⟩ rfl
  have h1 := ((mem_dyadicSecondCoset_iff (Nat.le_add_left 1 n)).mp hxn).2
  simp at h1

/-! ### 4. Exact Metric-Coset Bounds, Sharpness Counterexample, and Diameter
-/

/-- If `dist x y < 2⁻¹ ^ n`, then `y ∈ dyadicCoset n x`. -/
theorem mem_dyadicCoset_of_dist_lt {n : ℕ} {x y : CantorDyadicGroup}
    (h : dist x y < (2 : ℝ)⁻¹ ^ n) : y ∈ dyadicCoset n x :=
  mem_dyadicCoset_iff.mpr fun i hi ↦ (forall_lt_of_pontryaginDist_lt h i hi).symm

/-- If `y ∈ dyadicCoset n x`, then `dist x y ≤ 2⁻¹ ^ n`. -/
theorem dist_le_of_mem_dyadicCoset {n : ℕ} {x y : CantorDyadicGroup}
    (h : y ∈ dyadicCoset n x) : dist x y ≤ (2 : ℝ)⁻¹ ^ n :=
  pontryaginDist_le_of_forall_lt fun i hi ↦ (mem_dyadicCoset_iff.mp h i hi).symm

/-- Exact characterization of strict inequality `dist x y < 2⁻¹ ^ n`: `y ∈ dyadicCoset n x` and
`x` and `y` agree at at least one coordinate `i ≥ n`. -/
theorem dist_lt_iff_mem_dyadicCoset {n : ℕ} {x y : CantorDyadicGroup} :
    dist x y < (2 : ℝ)⁻¹ ^ n ↔ y ∈ dyadicCoset n x ∧ ∃ i ≥ n, x i = y i := by
  constructor
  · intro h
    have hcoset := mem_dyadicCoset_of_dist_lt h
    refine ⟨hcoset, ?_⟩
    by_contra! hne
    have heq : dist x y = (2 : ℝ)⁻¹ ^ n := by
      rw [dist_eq_pontryaginDist, pontryaginDist_eq_tsum_add_of_forall_lt
        fun i hi ↦ (mem_dyadicCoset_iff.mp hcoset i hi).symm]
      have htail : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + n + 1) *
          |((x (k + n)).val : ℝ) - ((y (k + n)).val : ℝ)|) =
          fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + n + 1) := funext fun k ↦ by
        rw [abs_val_sub_of_ne (hne (k + n) (Nat.le_add_left n k)), mul_one]
      rw [htail, tsum_two_inv_pow_add_succ]
    linarith
  · rintro ⟨hcoset, j, hj, hxj⟩
    rw [dist_eq_pontryaginDist, pontryaginDist_eq_tsum_add_of_forall_lt
      fun i hi ↦ (mem_dyadicCoset_iff.mp hcoset i hi).symm, ← tsum_two_inv_pow_add_succ n]
    refine ((summable_pontryaginDist_term x y).comp_injective (add_left_injective n)).tsum_lt_tsum
      (i := j - n)
      (fun _ ↦ mul_le_of_le_one_right (by positivity) (abs_val_sub_le_one _ _)) ?_
      (summable_two_inv_pow_add_succ n)
    have hjn : j - n + n = j := Nat.sub_add_cancel hj
    simp only [hjn, hxj, sub_self, abs_zero, mul_zero]; positivity

/-- Every coset `dyadicCoset n x` contains an element `y` at maximal distance `dist x y = 2⁻¹ ^ n`
(obtained by flipping all coordinates at indices `i ≥ n`). -/
theorem exists_mem_dyadicCoset_dist_eq (n : ℕ) (x : CantorDyadicGroup) :
    ∃ y ∈ dyadicCoset n x, dist x y = (2 : ℝ)⁻¹ ^ n := by
  let y : CantorDyadicGroup := ofSeq fun i ↦ if i < n then x i else x i + 1
  have hy : y ∈ dyadicCoset n x := mem_dyadicCoset_iff.mpr fun i hi ↦ by simp [y, hi]
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_pontryaginDist,
    pontryaginDist_eq_tsum_add_of_forall_lt fun i hi ↦ (mem_dyadicCoset_iff.mp hy i hi).symm]
  have htail : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + n + 1) *
      |((x (k + n)).val : ℝ) - ((y (k + n)).val : ℝ)|) =
      fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + n + 1) := funext fun k ↦ by
    have hlt : ¬ (k + n < n) := by omega
    have hne : x (k + n) ≠ y (k + n) := by
      simp only [y, ofSeq_apply, hlt, ↓reduceIte]; intro h
      have h10 : (1 : ZMod 2) = 0 := by simpa using congrArg (fun a ↦ a - x (k + n)) h.symm
      exact (by decide : (1 : ZMod 2) ≠ 0) h10
    rw [abs_val_sub_of_ne hne, mul_one]
  rw [htail, tsum_two_inv_pow_add_succ]

/-- The naive biconditional `dist x y < 2⁻¹ ^ n ↔ y ∈ dyadicCoset n x` fails for every `n : ℕ`,
since elements differing at all coordinates `i ≥ n` lie in `dyadicCoset n x` at distance
`2⁻¹ ^ n`. -/
theorem not_forall_dist_lt_iff_mem_dyadicCoset (n : ℕ) :
    ¬ (∀ x y : CantorDyadicGroup, dist x y < (2 : ℝ)⁻¹ ^ n ↔ y ∈ dyadicCoset n x) := by
  intro H; obtain ⟨y, hy_mem, hy_dist⟩ := exists_mem_dyadicCoset_dist_eq n 0
  linarith [(H 0 y).mpr hy_mem]

private theorem ofReal_two_inv_pow (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [ENNReal.ofReal_pow (by positivity), ← one_div, ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]

/-- Extended metric diameter of any level-`n` coset `dyadicCoset n x` equals `2⁻¹ ^ n`. -/
theorem ediam_dyadicCoset (n : ℕ) (x : CantorDyadicGroup) :
    Metric.ediam (dyadicCoset n x) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  apply le_antisymm
  · refine Metric.ediam_le fun u hu v hv ↦ ?_
    have hvu : v ∈ dyadicCoset n u := mem_dyadicCoset_iff.mpr fun i hi ↦
      (mem_dyadicCoset_iff.mp hv i hi).trans (mem_dyadicCoset_iff.mp hu i hi).symm
    rw [edist_dist, ← ofReal_two_inv_pow]
    exact ENNReal.ofReal_le_ofReal (dist_le_of_mem_dyadicCoset hvu)
  · obtain ⟨y, hy, hdist⟩ := exists_mem_dyadicCoset_dist_eq n x
    calc
      (2 : ℝ≥0∞)⁻¹ ^ n = ENNReal.ofReal (dist x y) := by rw [hdist, ofReal_two_inv_pow]
      _ = edist x y := (edist_dist x y).symm
      _ ≤ Metric.ediam (dyadicCoset n x) :=
        Metric.edist_le_ediam_of_mem (self_mem_dyadicCoset n x) hy

/-- Real metric diameter of any level-`n` coset `dyadicCoset n x` equals `2⁻¹ ^ n`. -/
theorem diam_dyadicCoset (n : ℕ) (x : CantorDyadicGroup) :
    Metric.diam (dyadicCoset n x) = (2 : ℝ)⁻¹ ^ n := by
  rw [Metric.diam, ediam_dyadicCoset, ← ofReal_two_inv_pow, ENNReal.toReal_ofReal (by positivity)]

/-! ### 5. Normalized Haar Measure and Hausdorff Dimension -/

/-- The normalized Haar probability measure on `CantorDyadicGroup`, normalized on the compact open
group `⊤ : PositiveCompacts CantorDyadicGroup`. -/
noncomputable def haar : Measure CantorDyadicGroup :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts CantorDyadicGroup)

theorem haar_def :
    haar = Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts CantorDyadicGroup) := rfl

/-- `haar` is an additive Haar measure on `CantorDyadicGroup`. -/
instance instIsAddHaarMeasureHaar : haar.IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure _

/-- `haar` is a probability measure (`haar Set.univ = 1`). -/
instance instIsProbabilityMeasureHaar : IsProbabilityMeasure haar where
  measure_univ := by
    rw [← TopologicalSpace.PositiveCompacts.coe_top, haar_def, Measure.addHaarMeasure_self]

private theorem haar_dyadicCoset_eq_haar_dyadicSubgroup (n : ℕ) (x : CantorDyadicGroup) :
    haar (dyadicCoset n x) = haar (dyadicSubgroup n : Set CantorDyadicGroup) := by
  have hpre : dyadicCoset n x =
      (fun y ↦ y + -x) ⁻¹' (dyadicSubgroup n : Set CantorDyadicGroup) := by
    ext y; simp [dyadicCoset_def, sub_eq_add_neg]
  rw [hpre, measure_preimage_add_right]

/-- The normalized Haar measure of `dyadicSubgroup n` is `2⁻¹ ^ n`. -/
theorem haar_dyadicSubgroup (n : ℕ) :
    haar (dyadicSubgroup n : Set CantorDyadicGroup) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  have huniv : (1 : ℝ≥0∞) = (2 ^ n : ℝ≥0∞) * haar (dyadicSubgroup n : Set CantorDyadicGroup) := by
    calc
      (1 : ℝ≥0∞) = haar Set.univ := measure_univ.symm
      _ = haar (⋃ j : Fin (2 ^ n), dyadicEnumCoset n j) := by rw [iUnion_dyadicEnumCoset]
      _ = ∑ j : Fin (2 ^ n), haar (dyadicEnumCoset n j) := by
        rw [measure_iUnion (pairwise_disjoint_dyadicEnumCoset n) fun j ↦ ?_, tsum_fintype]
        rw [dyadicEnumCoset_eq_dyadicCoset]; exact measurableSet_dyadicCoset n _
      _ = ∑ _j : Fin (2 ^ n), haar (dyadicSubgroup n : Set CantorDyadicGroup) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [dyadicEnumCoset_eq_dyadicCoset, haar_dyadicCoset_eq_haar_dyadicSubgroup]
      _ = (2 ^ n : ℝ≥0∞) * haar (dyadicSubgroup n : Set CantorDyadicGroup) := by simp
  have hne0 : ((2 : ℝ≥0∞) ^ n) ≠ 0 := by positivity
  have hnetop : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc
    haar (dyadicSubgroup n : Set CantorDyadicGroup) =
        ((2 : ℝ≥0∞) ^ n)⁻¹ *
          ((2 : ℝ≥0∞) ^ n * haar (dyadicSubgroup n : Set CantorDyadicGroup)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ = ((2 : ℝ≥0∞) ^ n)⁻¹ * 1 := by rw [← huniv]
    _ = (2 : ℝ≥0∞)⁻¹ ^ n := by rw [mul_one, ENNReal.inv_pow]

/-- Every level-`n` dyadic coset has normalized Haar measure `2⁻¹ ^ n`. -/
theorem haar_dyadicCoset (n : ℕ) (x : CantorDyadicGroup) :
    haar (dyadicCoset n x) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [haar_dyadicCoset_eq_haar_dyadicSubgroup, haar_dyadicSubgroup]

/-- `dyadicFirstCoset n` has normalized Haar measure `2⁻¹ ^ n`. -/
theorem haar_dyadicFirstCoset (n : ℕ) : haar (dyadicFirstCoset n) = (2 : ℝ≥0∞)⁻¹ ^ n :=
  haar_dyadicSubgroup n

/-- For `1 ≤ n`, `dyadicSecondCoset n` has normalized Haar measure `2⁻¹ ^ n`. -/
theorem haar_dyadicSecondCoset {n : ℕ} (hn : 1 ≤ n) :
    haar (dyadicSecondCoset n) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [dyadicSecondCoset_eq_dyadicEnumCoset hn, dyadicEnumCoset_eq_dyadicCoset, haar_dyadicCoset]

/-- Real-valued Haar measure of `dyadicCoset n x` equals `2⁻¹ ^ n`. -/
theorem haarReal_dyadicCoset (n : ℕ) (x : CantorDyadicGroup) :
    haar.real (dyadicCoset n x) = (2 : ℝ)⁻¹ ^ n := by
  rw [Measure.real, haar_dyadicCoset, ← ofReal_two_inv_pow, ENNReal.toReal_ofReal (by positivity)]

/-- Real-valued Haar measure of `dyadicFirstCoset n` equals `2⁻¹ ^ n`. -/
theorem haarReal_dyadicFirstCoset (n : ℕ) :
    haar.real (dyadicFirstCoset n) = (2 : ℝ)⁻¹ ^ n := by
  rw [Measure.real, haar_dyadicFirstCoset, ← ofReal_two_inv_pow,
    ENNReal.toReal_ofReal (by positivity)]

/-- For `1 ≤ n`, real-valued Haar measure of `dyadicSecondCoset n` equals `2⁻¹ ^ n`. -/
theorem haarReal_dyadicSecondCoset {n : ℕ} (hn : 1 ≤ n) :
    haar.real (dyadicSecondCoset n) = (2 : ℝ)⁻¹ ^ n := by
  rw [Measure.real, haar_dyadicSecondCoset hn, ← ofReal_two_inv_pow,
    ENNReal.toReal_ofReal (by positivity)]

/-- The normalized Haar measure on `CantorDyadicGroup` has no atoms (`haar {x} = 0`). -/
instance instNullSingletonClassHaar : NullSingletonClass haar where
  measure_singleton x := by
    have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto' hlim fun n ↦ ?_)
    rw [← haar_dyadicCoset n x]
    exact measure_mono (singleton_subset_iff.mpr (self_mem_dyadicCoset n x))

/-- The `1`-dimensional Hausdorff measure of `CantorDyadicGroup` is at most `1`. -/
theorem hausdorffMeasure_one_univ_le_one :
    μH[1] (Set.univ : Set CantorDyadicGroup) ≤ 1 := by
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hle := Measure.hausdorffMeasure_le_liminf_sum 1 (Set.univ : Set CantorDyadicGroup)
    (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ n) hlim (fun n (j : Fin (2 ^ n)) ↦ dyadicEnumCoset n j)
    (Eventually.of_forall fun n j ↦ by
      rw [dyadicEnumCoset_eq_dyadicCoset, ediam_dyadicCoset])
    (Eventually.of_forall fun n ↦ by rw [iUnion_dyadicEnumCoset])
  refine hle.trans ?_
  have hsum : (fun n : ℕ ↦ ∑ j : Fin (2 ^ n),
      Metric.ediam (dyadicEnumCoset n j) ^ (1 : ℝ)) = fun _ ↦ (1 : ℝ≥0∞) := funext fun n ↦ by
    have hterm : ∀ j : Fin (2 ^ n),
        Metric.ediam (dyadicEnumCoset n j) ^ (1 : ℝ) = (2 : ℝ≥0∞)⁻¹ ^ n := fun j ↦ by
      rw [ENNReal.rpow_one, dyadicEnumCoset_eq_dyadicCoset, ediam_dyadicCoset]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← ENNReal.inv_pow]
    exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  rw [hsum, liminf_const]

/-- Half the normalized Haar measure is dominated by the `1`-dimensional Hausdorff measure
`μH[1]` on `CantorDyadicGroup`. -/
theorem half_smul_haar_le_hausdorffMeasure_one :
    (2 : ℝ≥0∞)⁻¹ • haar ≤ (μH[1] : Measure CantorDyadicGroup) := by
  refine Measure.le_hausdorffMeasure 1 ((2 : ℝ≥0∞)⁻¹ • haar) (2 : ℝ≥0∞)⁻¹ (by norm_num)
    fun s hs ↦ ?_
  rw [ENNReal.rpow_one, smul_apply, smul_eq_mul]
  rcases eq_or_ne (Metric.ediam s) 0 with hd0 | hd0
  · simp [(Metric.ediam_eq_zero_iff.mp hd0).measure_zero haar]
  · classical
    have hd_pos : 0 < Metric.ediam s := pos_iff_ne_zero.mpr hd0
    have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hex : ∃ k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k ≤ Metric.ediam s := by
      obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hd_pos)).exists; exact ⟨k, hk.le⟩
    let k := Nat.find hex
    have hk_spec : (2 : ℝ≥0∞)⁻¹ ^ k ≤ Metric.ediam s := Nat.find_spec hex
    have hk_ne_zero : k ≠ 0 := by
      intro hk0; rw [hk0, pow_zero] at hk_spec
      have hbad : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ := hk_spec.trans hs
      norm_num at hbad
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne_zero
    have hlt_n : Metric.ediam s < (2 : ℝ≥0∞)⁻¹ ^ n := not_le.mp (Nat.find_min hex (by omega))
    rw [hn] at hk_spec
    have hne : s.Nonempty := by
      by_contra hempty
      exact hd0 (by rw [not_nonempty_iff_eq_empty.mp hempty, Metric.ediam_empty])
    obtain ⟨x, hx⟩ := hne
    have hsub : s ⊆ dyadicCoset n x := fun y hy ↦ by
      have hed : edist x y < (2 : ℝ≥0∞)⁻¹ ^ n :=
        (Metric.edist_le_ediam_of_mem hx hy).trans_lt hlt_n
      rw [edist_dist, ← ofReal_two_inv_pow] at hed
      exact mem_dyadicCoset_of_dist_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed)
    calc
      (2 : ℝ≥0∞)⁻¹ * haar s ≤ (2 : ℝ≥0∞)⁻¹ * haar (dyadicCoset n x) := by gcongr
      _ = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by rw [haar_dyadicCoset, pow_succ']
      _ ≤ Metric.ediam s := hk_spec

/-- The `1`-dimensional Hausdorff measure of `CantorDyadicGroup` is at least `2⁻¹`. -/
theorem half_le_hausdorffMeasure_one_univ :
    (2 : ℝ≥0∞)⁻¹ ≤ μH[1] (Set.univ : Set CantorDyadicGroup) :=
  (by simp : (2 : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞)⁻¹ • haar) Set.univ).trans_le
    (half_smul_haar_le_hausdorffMeasure_one Set.univ)

/-- The Hausdorff dimension of `CantorDyadicGroup` equals `1`. -/
theorem dimH_univ : dimH (Set.univ : Set CantorDyadicGroup) = 1 := by
  have hne0 : μH[(1 : ℝ≥0)] (Set.univ : Set CantorDyadicGroup) ≠ 0 := by
    rw [NNReal.coe_one]
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) half_le_hausdorffMeasure_one_univ)
  have hnetop : μH[(1 : ℝ≥0)] (Set.univ : Set CantorDyadicGroup) ≠ ⊤ := by
    rw [NNReal.coe_one]
    exact ne_of_lt (lt_of_le_of_lt hausdorffMeasure_one_univ_le_one ENNReal.one_lt_top)
  simpa using dimH_of_hausdorffMeasure_ne_zero_ne_top hne0 hnetop

end CantorDyadicGroup
