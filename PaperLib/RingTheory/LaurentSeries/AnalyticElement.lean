module

public import PaperLib.RingTheory.LaurentSeries.AmiceRing
public import TauCeti.RingTheory.PowerSeries.Cartier
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.Algebra

/-!
# Krasner Analytic Elements and Open-Disc Analytic Elements

Over a complete ultrametric normed field $K$, the *field of Krasner analytic elements* $E_K$ is the
topological closure of $\mathrm{RatFunc}\,K$ inside the Amice ring $\mathcal{A}_K$. Equipped with
the restricted Gauss norm, $E_K$ is a complete ultrametric normed extension field of $K$ stable
under the derivations $\frac{d}{dZ}$, $Z \frac{d}{dZ}$, monomial substitutions $Z \mapsto Z^m$, and
isometric Frobenius lifts. Relative to an algebraically closed complete ultrametric extension
$L / K$ with isometric inclusion, completing the subalgebra $K_0(X) \subseteq K(X)$ of rational
functions regular on the open unit disc $\{x \in L \mid \lVert x \rVert < 1\}$ yields the subalgebra
$E_{0, K}$ of open-disc analytic elements, characterized by the Mittag-Leffler theorem
$E_{0, K} = \{f \in E_K \mid \forall n < 0,\; f_n = 0\} = E_K \cap K\llbracket Z \rrbracket$ and
stable under residue-zero Cartier operators.

## Main declarations

* `LaurentSeries.AnalyticElement`: the complete ultrametric normed field $E_K$ of Krasner analytic
  elements (`instNormedField`, `instIsUltrametricDist`, `instCompleteSpace`, `instNormedAlgebra`),
  with isometric inclusion `toAmice` and dense rational embedding `ofRatFunc`.
* `LaurentSeries.AnalyticElement.map`, `LaurentSeries.AnalyticElement.deriv`,
  `LaurentSeries.AnalyticElement.eulerDeriv`, `LaurentSeries.AnalyticElement.expand`,
  `LaurentSeries.AnalyticElement.frobeniusLift`: isometric functoriality, continuous derivations,
  monomial expansion, and Frobenius lifts on $E_K$.
* `RatFunc.isRegularOnOpenUnitDiscSubalgebra`,
  `RatFunc.mem_isRegularOnOpenUnitDiscSubalgebra_iff_denom`,
  `LaurentSeries.norm_coeff_zero_eq_gaussNorm_of_aeval_ne_zero`: open-disc rational functions
  $K_0(X)$ and boundary Gauss-norm attainment at degree $0$.
* `LaurentSeries.DiscAnalyticElement`, `LaurentSeries.mem_discAnalyticElement_iff`: open-disc
  analytic elements $E_{0, K}$ and their Mittag-Leffler characterization.
* `LaurentSeries.DiscAnalyticElement.toPowerSeries`,
  `LaurentSeries.DiscAnalyticElement.cartier`,
  `LaurentSeries.DiscAnalyticElement.toPowerSeries_cartier`,
  `LaurentSeries.DiscAnalyticElement.norm_cartier_le`: formal power series embedding and stability
  under derivations, expansion, and residue-zero Cartier operators.

## References

* Daniel Vargas-Montoya, *On the Algebraic Independence of $E$- and $G$-Functions, I: A $p$-adic
  Criterion*, arXiv:2502.00768 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

open Filter
open scoped Topology PowerSeries nonZeroDivisors Polynomial

namespace LaurentSeries

/-- The field $E_K$ of Krasner analytic elements over a complete ultrametric normed field $K$,
defined as the topological closure of `Set.range AmiceRing.ofRatFunc` inside `AmiceRing K`. -/
structure AnalyticElement (K : Type u) [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : Type u where
  /-- Underlying Amice series of an analytic element. -/
  val : AmiceRing K
  /-- Membership in the Gauss-norm closure of rational functions. -/
  property : val ∈ closure (Set.range (AmiceRing.ofRatFunc (K := K)))

namespace AnalyticElement

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

@[ext] theorem ext {f g : AnalyticElement K} (h : f.val = g.val) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact h

theorem mem_topologicalClosure_ofRatFunc_iff (x : AmiceRing K) :
    x ∈ (AmiceRing.ofRatFunc (K := K)).range.topologicalClosure ↔
      x ∈ closure (Set.range (AmiceRing.ofRatFunc (K := K))) := by
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, AlgHom.coe_range]

@[instance_reducible] noncomputable instance instZero : Zero (AnalyticElement K) where
  zero := ⟨0, (mem_topologicalClosure_ofRatFunc_iff 0).mp
    (AmiceRing.ofRatFunc (K := K)).range.topologicalClosure.zero_mem⟩

@[instance_reducible] noncomputable instance instOne : One (AnalyticElement K) where
  one := ⟨1, (mem_topologicalClosure_ofRatFunc_iff 1).mp
    (AmiceRing.ofRatFunc (K := K)).range.topologicalClosure.one_mem⟩

@[instance_reducible] noncomputable instance instAdd : Add (AnalyticElement K) where
  add f g := ⟨f.val + g.val, (mem_topologicalClosure_ofRatFunc_iff _).mp <|
    (AmiceRing.ofRatFunc (K := K)).range.topologicalClosure.add_mem
      ((mem_topologicalClosure_ofRatFunc_iff _).mpr f.property)
      ((mem_topologicalClosure_ofRatFunc_iff _).mpr g.property)⟩

@[instance_reducible] noncomputable instance instNeg : Neg (AnalyticElement K) where
  neg f := ⟨-f.val, (mem_topologicalClosure_ofRatFunc_iff _).mp <|
    (AmiceRing.ofRatFunc (K := K)).range.topologicalClosure.neg_mem
      ((mem_topologicalClosure_ofRatFunc_iff _).mpr f.property)⟩

@[instance_reducible] noncomputable instance instSub : Sub (AnalyticElement K) where
  sub f g := ⟨f.val - g.val, (mem_topologicalClosure_ofRatFunc_iff _).mp <|
    (AmiceRing.ofRatFunc (K := K)).range.topologicalClosure.sub_mem
      ((mem_topologicalClosure_ofRatFunc_iff _).mpr f.property)
      ((mem_topologicalClosure_ofRatFunc_iff _).mpr g.property)⟩

@[instance_reducible] noncomputable instance instMul : Mul (AnalyticElement K) where
  mul f g := ⟨f.val * g.val, (mem_topologicalClosure_ofRatFunc_iff _).mp <|
    (AmiceRing.ofRatFunc (K := K)).range.topologicalClosure.mul_mem
      ((mem_topologicalClosure_ofRatFunc_iff _).mpr f.property)
      ((mem_topologicalClosure_ofRatFunc_iff _).mpr g.property)⟩

@[instance_reducible] noncomputable instance instSMul : SMul K (AnalyticElement K) where
  smul c f := ⟨c • f.val, (mem_topologicalClosure_ofRatFunc_iff _).mp <|
    Subalgebra.smul_mem (AmiceRing.ofRatFunc (K := K)).range.topologicalClosure
      ((mem_topologicalClosure_ofRatFunc_iff _).mpr f.property) c⟩

@[simp] theorem val_zero : (0 : AnalyticElement K).val = 0 := rfl

@[simp] theorem val_one : (1 : AnalyticElement K).val = 1 := rfl

@[simp] theorem val_add (f g : AnalyticElement K) : (f + g).val = f.val + g.val := rfl

@[simp] theorem val_neg (f : AnalyticElement K) : (-f).val = -f.val := rfl

@[simp] theorem val_sub (f g : AnalyticElement K) : (f - g).val = f.val - g.val := rfl

@[simp] theorem val_mul (f g : AnalyticElement K) : (f * g).val = f.val * g.val := rfl

@[simp] theorem val_smul (c : K) (f : AnalyticElement K) : (c • f).val = c • f.val := rfl

@[instance_reducible] noncomputable instance instAddCommGroup : AddCommGroup (AnalyticElement K) :=
  { add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _), zero_add := fun _ ↦ ext (zero_add _),
    add_zero := fun _ ↦ ext (add_zero _), nsmul := nsmulRec, zsmul := zsmulRec,
    neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _),
    add_comm := fun _ _ ↦ ext (add_comm _ _) }

theorem val_nsmul (n : ℕ) (f : AnalyticElement K) : (n • f).val = n • f.val := by
  induction n with | zero => simp | succ n ih => rw [succ_nsmul, val_add, ih, succ_nsmul]

theorem val_zsmul (n : ℤ) (f : AnalyticElement K) : (n • f).val = n • f.val := by
  cases n with
  | ofNat n => simp [val_nsmul]
  | negSucc n => rw [negSucc_zsmul, val_neg, val_nsmul, negSucc_zsmul]

@[instance_reducible] noncomputable instance instCommRing : CommRing (AnalyticElement K) :=
  { instAddCommGroup, instMul, instOne with
    zero_mul := fun _ ↦ ext (zero_mul _), mul_zero := fun _ ↦ ext (mul_zero _),
    one_mul := fun _ ↦ ext (one_mul _), mul_one := fun _ ↦ ext (mul_one _),
    left_distrib := fun _ _ _ ↦ ext (mul_add _ _ _),
    right_distrib := fun _ _ _ ↦ ext (add_mul _ _ _),
    mul_comm := fun _ _ ↦ ext (mul_comm _ _), mul_assoc := fun _ _ _ ↦ ext (mul_assoc _ _ _) }

@[simp] theorem val_pow (f : AnalyticElement K) (n : ℕ) : (f ^ n).val = f.val ^ n := by
  induction n with | zero => rfl | succ n ih => rw [pow_succ, val_mul, ih, pow_succ]

/-- Every nonzero element in the Gauss-norm closure of rational functions inside `AmiceRing K`
has a multiplicative inverse in that same closure. -/
theorem exists_inv_mem_closure {x : AmiceRing K}
    (hx : x ∈ closure (Set.range (AmiceRing.ofRatFunc (K := K)))) (hne : x ≠ 0) :
    ∃ y ∈ closure (Set.range (AmiceRing.ofRatFunc (K := K))), x * y = 1 := by
  let δ : ℝ := ‖x‖
  have hδ : 0 < δ := norm_pos_iff.mpr hne
  have hex (k : ℕ) : ∃ r : RatFunc K,
      ‖x - AmiceRing.ofRatFunc r‖ < min (δ / 2) (1 / ((k : ℝ) + 1)) := by
    obtain ⟨z, ⟨r, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hx
      (min (δ / 2) (1 / ((k : ℝ) + 1))) (lt_min (half_pos hδ) (by positivity))
    exact ⟨r, by simpa [dist_eq_norm] using hdist⟩
  choose r hr using hex
  have hr_tendsto : Tendsto (fun k ↦ AmiceRing.ofRatFunc (r k)) atTop (𝓝 x) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (Nat.cast_add_one_pos N) (add_le_add_left (Nat.cast_le.mpr hk) 1)
      exact lt_of_le_of_lt ((hr k).le.trans ((min_le_right _ _).trans hle)) hN
  have hr_norm (k : ℕ) : ‖AmiceRing.ofRatFunc (r k)‖ = δ := by
    have hlt : ‖x - AmiceRing.ofRatFunc (r k)‖ < ‖x‖ :=
      (hr k).trans_le ((min_le_left _ _).trans (half_lt_self hδ).le)
    refine le_antisymm ?_ ?_
    · rw [show AmiceRing.ofRatFunc (r k) = x - (x - AmiceRing.ofRatFunc (r k)) by abel,
        sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le le_rfl (by rw [norm_neg]; exact hlt.le))
    · have hm : ‖x‖ ≤ max ‖AmiceRing.ofRatFunc (r k)‖ ‖x - AmiceRing.ofRatFunc (r k)‖ := by
        simpa [add_sub_cancel] using IsUltrametricDist.norm_add_le_max
          (AmiceRing.ofRatFunc (r k)) (x - AmiceRing.ofRatFunc (r k))
      exact (le_max_iff.mp hm).resolve_right hlt.not_ge
  have hr_ne (k : ℕ) : r k ≠ 0 := fun h0 ↦ hδ.ne (by simpa [h0] using hr_norm k)
  have hinv_mul (k : ℕ) : AmiceRing.ofRatFunc (r k) * AmiceRing.ofRatFunc (r k)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (hr_ne k), map_one]
  have hinv_norm (k : ℕ) : ‖AmiceRing.ofRatFunc (r k)⁻¹‖ = δ⁻¹ := by
    have hp := congrArg norm (hinv_mul k)
    rw [norm_mul, hr_norm k, norm_one] at hp; exact eq_inv_of_mul_eq_one_right hp
  have hcauchy : CauchySeq fun k ↦ AmiceRing.ofRatFunc (r k)⁻¹ := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hr_tendsto.cauchySeq
      (ε * (δ * δ)) (mul_pos hε (mul_pos hδ hδ))
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    have hsub : (r k)⁻¹ - (r l)⁻¹ = (r k)⁻¹ * (r l)⁻¹ * (r l - r k) := by
      rw [inv_sub_inv' (hr_ne k) (hr_ne l)]; ring
    rw [dist_eq_norm, ← map_sub, hsub, map_mul, map_mul, norm_mul, norm_mul,
      hinv_norm k, hinv_norm l, map_sub]
    have hdl : ‖AmiceRing.ofRatFunc (r l) - AmiceRing.ofRatFunc (r k)‖ < ε * (δ * δ) := by
      simpa [dist_eq_norm] using hN l hl k hk
    exact (mul_lt_mul_of_pos_left hdl (by positivity)).trans_eq (by field_simp)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨y, isClosed_closure.mem_of_tendsto hy
    (Eventually.of_forall fun k ↦ subset_closure ⟨(r k)⁻¹, rfl⟩),
    tendsto_nhds_unique (hr_tendsto.mul hy)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hinv_mul k).symm))⟩

@[instance_reducible] noncomputable instance instInv : Inv (AnalyticElement K) where
  inv f := by
    classical
    exact if h : f.val = 0 then 0
      else ⟨(exists_inv_mem_closure f.property h).choose,
        (exists_inv_mem_closure f.property h).choose_spec.1⟩

@[instance_reducible]
noncomputable instance instDiv : Div (AnalyticElement K) := ⟨fun f g ↦ f * g⁻¹⟩

/-- Normed group structure on `AnalyticElement K` restricted from `AmiceRing K`. -/
@[instance_reducible]
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (AnalyticElement K) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ ‖f.val‖, map_zero' := norm_zero,
      add_le' := fun f g ↦ norm_add_le f.val g.val, neg' := fun f ↦ norm_neg f.val,
      eq_zero_of_map_eq_zero' := fun _ h ↦ ext (norm_eq_zero.mp h) }

@[simp] theorem norm_val (f : AnalyticElement K) : ‖f.val‖ = ‖f‖ := rfl

theorem dist_val (f g : AnalyticElement K) : dist f.val g.val = dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← val_sub, norm_val]

@[instance_reducible] noncomputable instance instField : Field (AnalyticElement K) where
  __ := instCommRing
  __ := instInv
  __ := instDiv
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg val h)⟩
  mul_inv_cancel f hf := ext <| by
    classical
    have hfv : f.val ≠ 0 := fun h0 ↦ hf (ext h0)
    change f.val * (if h : f.val = 0 then (0 : AnalyticElement K) else _).val = 1
    simp only [hfv, ↓reduceDIte]; exact (exists_inv_mem_closure f.property hfv).choose_spec.2
  inv_zero := ext <| by
    classical
    change (if h : (0 : AmiceRing K) = 0 then (0 : AnalyticElement K) else _).val = 0
    simp only [↓reduceDIte, val_zero]
  div_eq_mul_inv _ _ := rfl
  qsmul := _
  nnqsmul := _

/-- `AnalyticElement K` is a normed field under the restricted Gauss norm. -/
@[instance_reducible] noncomputable instance instNormedField : NormedField (AnalyticElement K) :=
  { instField, instNormedAddCommGroup with norm_mul := fun f g ↦ norm_mul f.val g.val }

/-- Ultrametric distance on `AnalyticElement K`. -/
instance instIsUltrametricDist : IsUltrametricDist (AnalyticElement K) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g ↦
    AmiceRing.norm_add_le_max f.val g.val

/-- `AnalyticElement K` is complete with respect to the Gauss norm. -/
instance instCompleteSpace : CompleteSpace (AnalyticElement K) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  have hFc : CauchySeq fun k ↦ (F k).val := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF ε hε
    exact ⟨N, fun k hk l hl ↦ by rw [dist_val]; exact hN k hk l hl⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hFc
  refine ⟨⟨y, isClosed_closure.mem_of_tendsto hy (Eventually.of_forall fun k ↦ (F k).property)⟩,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy ε hε
  exact ⟨N, fun k hk ↦ by rw [← dist_val]; exact hN k hk⟩

@[instance_reducible] noncomputable instance instModule : Module K (AnalyticElement K) :=
  { one_smul := fun _ ↦ ext (one_smul K _), mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _),
    smul_zero := fun _ ↦ ext (smul_zero _), smul_add := fun _ _ _ ↦ ext (smul_add _ _ _),
    add_smul := fun _ _ _ ↦ ext (add_smul _ _ _), zero_smul := fun _ ↦ ext (zero_smul K _) }

@[instance_reducible] noncomputable instance instAlgebra : Algebra K (AnalyticElement K) where
  __ := instModule
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap K (AmiceRing K) c, (mem_topologicalClosure_ofRatFunc_iff _).mp
        ((AmiceRing.ofRatFunc (K := K)).range.topologicalClosure.algebraMap_mem c)⟩,
      map_one' := ext (map_one _), map_mul' := fun a b ↦ ext (map_mul _ a b),
      map_zero' := ext (map_zero _), map_add' := fun a b ↦ ext (map_add _ a b) }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := ext (Algebra.smul_def c f.val)

/-- `AnalyticElement K` is a normed `K`-algebra. -/
@[instance_reducible]
noncomputable instance instNormedAlgebra : NormedAlgebra K (AnalyticElement K) :=
  { instAlgebra with norm_smul_le := fun c f ↦ norm_smul_le c f.val }

/-- Isometric $K$-algebra inclusion $E_K \hookrightarrow \mathcal{A}_K$. -/
noncomputable def toAmice : AnalyticElement K →ₐ[K] AmiceRing K :=
  { toFun := val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

@[simp] theorem toAmice_apply (f : AnalyticElement K) : toAmice f = f.val := rfl

@[simp] theorem norm_toAmice (f : AnalyticElement K) : ‖toAmice f‖ = ‖f‖ := rfl

theorem isometry_toAmice : Isometry (toAmice (K := K)) := Isometry.of_dist_eq dist_val

theorem toAmice_injective : Function.Injective (toAmice (K := K)) := fun _ _ ↦ ext

/-- Canonical dense $K$-algebra embedding $\mathrm{RatFunc}\,K \hookrightarrow E_K$. -/
noncomputable def ofRatFunc : RatFunc K →ₐ[K] AnalyticElement K :=
  { toFun := fun r ↦ ⟨AmiceRing.ofRatFunc r, subset_closure ⟨r, rfl⟩⟩,
    map_one' := ext (map_one _), map_mul' := fun a b ↦ ext (map_mul _ a b),
    map_zero' := ext (map_zero _), map_add' := fun a b ↦ ext (map_add _ a b),
    commutes' := fun c ↦ ext (AlgHom.commutes _ c) }

@[simp] theorem val_ofRatFunc (r : RatFunc K) :
    (ofRatFunc r).val = AmiceRing.ofRatFunc r := rfl

theorem toAmice_ofRatFunc (r : RatFunc K) :
    toAmice (ofRatFunc r) = AmiceRing.ofRatFunc r := rfl

/-- `ofRatFunc` has dense range in `AnalyticElement K`. -/
theorem denseRange_ofRatFunc : DenseRange (ofRatFunc (K := K)) := fun f ↦ by
  rw [Metric.mem_closure_range_iff]; intro ε hε
  obtain ⟨_, ⟨r, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp f.property ε hε
  exact ⟨r, by rw [← dist_val]; exact hy⟩

/-- Isometric functoriality of `AnalyticElement` along a norm-preserving field homomorphism. -/
noncomputable def map {K' : Type v} [NormedField K'] [IsUltrametricDist K'] [CompleteSpace K']
    (φ : K →+* K') (hφ : ∀ x, ‖φ x‖ = ‖x‖) : AnalyticElement K →+* AnalyticElement K' where
  toFun f := ⟨AmiceRing.map φ hφ f.val, closure_mono
    (by rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨_, (AmiceRing.map_ofRatFunc φ hφ r).symm⟩)
    (image_closure_subset_closure_image (AmiceRing.continuous_map φ hφ) ⟨f.val, f.property, rfl⟩)⟩
  map_one' := ext (map_one _)
  map_mul' f g := ext (map_mul _ f.val g.val)
  map_zero' := ext (map_zero _)
  map_add' f g := ext (map_add _ f.val g.val)

@[simp] theorem val_map {K' : Type v} [NormedField K'] [IsUltrametricDist K']
    [CompleteSpace K'] (φ : K →+* K') (hφ : ∀ x, ‖φ x‖ = ‖x‖) (f : AnalyticElement K) :
    (AnalyticElement.map φ hφ f).val = AmiceRing.map φ hφ f.val := rfl

theorem toAmice_map {K' : Type v} [NormedField K'] [IsUltrametricDist K']
    [CompleteSpace K'] (φ : K →+* K') (hφ : ∀ x, ‖φ x‖ = ‖x‖) (f : AnalyticElement K) :
    toAmice (AnalyticElement.map φ hφ f) = AmiceRing.map φ hφ (toAmice f) := rfl

@[simp] theorem norm_map {K' : Type v} [NormedField K'] [IsUltrametricDist K'] [CompleteSpace K']
    (φ : K →+* K') (hφ : ∀ x, ‖φ x‖ = ‖x‖) (f : AnalyticElement K) :
    ‖AnalyticElement.map φ hφ f‖ = ‖f‖ := AmiceRing.norm_map φ hφ f.val

/-- `AnalyticElement.map` is an isometry. -/
theorem isometry_map {K' : Type v} [NormedField K'] [IsUltrametricDist K'] [CompleteSpace K']
    (φ : K →+* K') (hφ : ∀ x, ‖φ x‖ = ‖x‖) : Isometry (AnalyticElement.map φ hφ) :=
  Isometry.of_dist_eq fun f g ↦ by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_map φ hφ]

theorem map_ofRatFunc {K' : Type v} [NormedField K'] [IsUltrametricDist K'] [CompleteSpace K']
    (φ : K →+* K') (hφ : ∀ x, ‖φ x‖ = ‖x‖) (r : RatFunc K) :
    AnalyticElement.map φ hφ (ofRatFunc r) =
      ofRatFunc (RatFunc.mapRingHom (Polynomial.mapRingHom φ)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (fun _ _ h ↦ Polynomial.map_injective φ φ.injective h)) r) :=
  ext (AmiceRing.map_ofRatFunc φ hφ r)

theorem deriv_mem_closure (f : AnalyticElement K) :
    AmiceRing.deriv f.val ∈ closure (Set.range (AmiceRing.ofRatFunc (K := K))) :=
  closure_mono
    (by rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨RatFunc.deriv r, (AmiceRing.deriv_ofRatFunc r).symm⟩)
    (image_closure_subset_closure_image AmiceRing.continuous_deriv ⟨f.val, f.property, rfl⟩)

/-- Continuous formal $K$-derivation $\frac{d}{dZ}$ on `AnalyticElement K`. -/
noncomputable def deriv : Derivation K (AnalyticElement K) (AnalyticElement K) :=
  { toFun := fun f ↦ ⟨AmiceRing.deriv f.val, deriv_mem_closure f⟩,
    map_add' := fun f g ↦ ext (map_add AmiceRing.deriv f.val g.val),
    map_smul' := fun c f ↦ ext (AmiceRing.deriv.toLinearMap.map_smul c f.val),
    map_one_eq_zero' := ext AmiceRing.deriv.map_one_eq_zero,
    leibniz' := fun f g ↦ ext (AmiceRing.deriv.leibniz f.val g.val) }

@[simp] theorem val_deriv (f : AnalyticElement K) :
    (deriv f).val = AmiceRing.deriv f.val := rfl

theorem toAmice_deriv (f : AnalyticElement K) :
    toAmice (deriv f) = AmiceRing.deriv (toAmice f) := rfl

theorem norm_deriv_le (f : AnalyticElement K) : ‖deriv f‖ ≤ ‖f‖ := AmiceRing.norm_deriv_le f.val

theorem deriv_ofRatFunc (r : RatFunc K) : deriv (ofRatFunc r) = ofRatFunc (RatFunc.deriv r) :=
  ext (AmiceRing.deriv_ofRatFunc r)

theorem eulerDeriv_mem_closure (f : AnalyticElement K) :
    AmiceRing.eulerDeriv f.val ∈ closure (Set.range (AmiceRing.ofRatFunc (K := K))) := by
  rw [AmiceRing.eulerDeriv_eq_Z_mul_deriv, ← AmiceRing.ofRatFunc_X]
  exact (mem_topologicalClosure_ofRatFunc_iff _).mp <|
    (AmiceRing.ofRatFunc (K := K)).range.topologicalClosure.mul_mem
      ((mem_topologicalClosure_ofRatFunc_iff _).mpr (subset_closure ⟨RatFunc.X, rfl⟩))
      ((mem_topologicalClosure_ofRatFunc_iff _).mpr (deriv_mem_closure f))

/-- Continuous Euler $K$-derivation $Z \frac{d}{dZ}$ on `AnalyticElement K`. -/
noncomputable def eulerDeriv : Derivation K (AnalyticElement K) (AnalyticElement K) :=
  { toFun := fun f ↦ ⟨AmiceRing.eulerDeriv f.val, eulerDeriv_mem_closure f⟩,
    map_add' := fun f g ↦ ext (map_add AmiceRing.eulerDeriv f.val g.val),
    map_smul' := fun c f ↦ ext (AmiceRing.eulerDeriv.toLinearMap.map_smul c f.val),
    map_one_eq_zero' := ext AmiceRing.eulerDeriv.map_one_eq_zero,
    leibniz' := fun f g ↦ ext (AmiceRing.eulerDeriv.leibniz f.val g.val) }

@[simp] theorem val_eulerDeriv (f : AnalyticElement K) :
    (eulerDeriv f).val = AmiceRing.eulerDeriv f.val := rfl

theorem toAmice_eulerDeriv (f : AnalyticElement K) :
    toAmice (eulerDeriv f) = AmiceRing.eulerDeriv (toAmice f) := rfl

theorem norm_eulerDeriv_le (f : AnalyticElement K) : ‖eulerDeriv f‖ ≤ ‖f‖ :=
  AmiceRing.norm_eulerDeriv_le f.val

/-- Auxiliary Frobenius-type series map on `AmiceRing K`. -/
noncomputable def amiceFrobeniusLiftFun (m : ℕ) (hm : m ≠ 0) (σ : K →+* K)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (f : AmiceRing K) : AmiceRing K where
  coeff k := if (m : ℤ) ∣ k then σ (f.coeff (k / (m : ℤ))) else 0
  tendsto_neg_coeff := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_neg_coeff ε hε
    refine ⟨m * N + m, fun j hj ↦ ?_⟩; rw [dist_zero_right]
    split_ifs with hd
    · obtain ⟨q, hq⟩ := hd
      have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hq_le : q ≤ -(N : ℤ) := by nlinarith
      have hlt := hN (-q).toNat (by omega)
      rw [hq, Int.mul_ediv_cancel_left q hm_pos.ne', hσ]
      rwa [show -((-q).toNat : ℤ) = q by omega, dist_zero_right] at hlt
    · simp [hε]
  bddAbove_norm_coeff := ⟨‖f‖, Set.forall_mem_range.mpr fun k ↦ by
    split_ifs
    · rw [hσ]; exact AmiceRing.norm_coeff_le_norm f _
    · exact norm_zero.trans_le (norm_nonneg f)⟩

@[simp] theorem coeff_amiceFrobeniusLiftFun (m : ℕ) (hm : m ≠ 0) (σ : K →+* K)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (f : AmiceRing K) (k : ℤ) :
    (amiceFrobeniusLiftFun m hm σ hσ f).coeff k =
      if (m : ℤ) ∣ k then σ (f.coeff (k / (m : ℤ))) else 0 := rfl

/-- Frobenius-type ring endomorphism on `AmiceRing K` sending
$\sum_{n \in \mathbb{Z}} a_n Z^n \mapsto \sum_{n \in \mathbb{Z}} \sigma(a_n) Z^{n m}$. -/
noncomputable def amiceFrobeniusLift (m : ℕ) (hm : m ≠ 0) (σ : K →+* K)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) : AmiceRing K →+* AmiceRing K where
  toFun := amiceFrobeniusLiftFun m hm σ hσ
  map_one' := AmiceRing.ext fun k ↦ by
    rw [coeff_amiceFrobeniusLiftFun, AmiceRing.coeff_one]
    by_cases hk : k = 0
    · subst hk; simp
    · by_cases hd : (m : ℤ) ∣ k
      · obtain ⟨q, rfl⟩ := hd
        simp [show (m : ℤ) ∣ (m : ℤ) * q from ⟨q, rfl⟩,
          Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hm),
          show q ≠ 0 from fun h0 ↦ hk (by simp [h0]), hk]
      · simp [hd, hk]
  map_zero' := AmiceRing.ext fun _ ↦ by simp
  map_add' f g := AmiceRing.ext fun k ↦ by
    simp only [AmiceRing.coeff_add, coeff_amiceFrobeniusLiftFun]
    by_cases hd : (m : ℤ) ∣ k <;> simp [hd]
  map_mul' f g := AmiceRing.ext fun k ↦ by
    rw [coeff_amiceFrobeniusLiftFun, AmiceRing.coeff_mul]
    have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
    by_cases hk : (m : ℤ) ∣ k
    · obtain ⟨n, rfl⟩ := hk
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨n, rfl⟩).elim, Int.mul_ediv_cancel_left n hmZ,
        AmiceRing.coeff_mul]
      have hcont : Continuous σ :=
        (Isometry.of_dist_eq fun x y ↦ by rw [dist_eq_norm, dist_eq_norm, ← map_sub, hσ]).continuous
      rw [← ((AmiceRing.summable_coeff_mul_coeff f g n).hasSum.map σ hcont).tsum_eq]
      refine (tsum_congr fun j ↦ ?_).trans
        (Function.Injective.tsum_eq (g := fun j : ℤ ↦ (m : ℤ) * j)
          (f := fun i : ℤ ↦ (amiceFrobeniusLiftFun m hm σ hσ f).coeff i *
            (amiceFrobeniusLiftFun m hm σ hσ g).coeff ((m : ℤ) * n - i))
          (fun a b h ↦ mul_left_cancel₀ hmZ h) fun i hi ↦ ?_)
      · have hsub : ((m : ℤ) * n - (m : ℤ) * j) / (m : ℤ) = n - j := by
          rw [show (m : ℤ) * n - (m : ℤ) * j = (m : ℤ) * (n - j) by ring,
            Int.mul_ediv_cancel_left _ hmZ]
        simp [Function.comp_apply, show (m : ℤ) ∣ (m : ℤ) * j from ⟨j, rfl⟩,
          show (m : ℤ) ∣ (m : ℤ) * n - (m : ℤ) * j from ⟨n - j, by ring⟩,
          Int.mul_ediv_cancel_left _ hmZ, hsub, map_mul]
      · by_contra hnot
        exact hi (by simp [show ¬ (m : ℤ) ∣ i from fun ⟨j, hj⟩ ↦ hnot ⟨j, hj.symm⟩])
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      refine ((tsum_congr fun i ↦ ?_).trans tsum_zero).symm
      by_cases hi : (m : ℤ) ∣ i
      · simp [hi, show ¬ (m : ℤ) ∣ k - i from fun hsub ↦ hk (by simpa using dvd_add hi hsub)]
      · simp [hi]

private lemma norm_amiceFrobeniusLift (m : ℕ) (hm : m ≠ 0) (σ : K →+* K)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (f : AmiceRing K) : ‖amiceFrobeniusLift m hm σ hσ f‖ = ‖f‖ := by
  have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
  refine le_antisymm (AmiceRing.norm_le_iff.mpr fun k ↦ ?_) (AmiceRing.norm_le_iff.mpr fun n ↦ ?_)
  · change ‖if (m : ℤ) ∣ k then σ (f.coeff (k / (m : ℤ))) else 0‖ ≤ ‖f‖
    split_ifs
    · rw [hσ]; exact AmiceRing.norm_coeff_le_norm f _
    · exact norm_zero.trans_le (norm_nonneg f)
  · have hc : (amiceFrobeniusLift m hm σ hσ f).coeff ((m : ℤ) * n) = σ (f.coeff n) := by
      change (if (m : ℤ) ∣ (m : ℤ) * n then σ (f.coeff (((m : ℤ) * n) / (m : ℤ))) else 0) = _
      simp [show (m : ℤ) ∣ (m : ℤ) * n from ⟨n, rfl⟩, Int.mul_ediv_cancel_left n hmZ]
    simpa [hc, hσ] using AmiceRing.norm_coeff_le_norm (amiceFrobeniusLift m hm σ hσ f) ((m : ℤ) * n)

private lemma amiceFrobeniusLift_ofPolynomial (m : ℕ) (hm : m ≠ 0) (σ : K →+* K)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (P : K[X]) : amiceFrobeniusLift m hm σ hσ (AmiceRing.ofPolynomial P) =
      AmiceRing.ofPolynomial (Polynomial.expand K m (P.map σ)) := by
  have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  ext k; change (if (m : ℤ) ∣ k then σ ((AmiceRing.ofPolynomial P).coeff (k / (m : ℤ))) else 0) = _
  simp only [AmiceRing.coeff_ofPolynomial]
  by_cases hk0 : 0 ≤ k
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hk0).elim, Polynomial.coeff_expand hm_pos]
    by_cases hdvd : m ∣ k.toNat
    · obtain ⟨q, hq⟩ := hdvd
      have hk_eq : k = (m : ℤ) * (q : ℤ) := by
        have := congrArg (Nat.cast (R := ℤ)) hq; rwa [Int.toNat_of_nonneg hk0, Nat.cast_mul] at this
      simp [show m ∣ k.toNat from ⟨q, hq⟩, show (m : ℤ) ∣ k from ⟨q, hk_eq⟩, Int.natCast_nonneg q,
        show k / (m : ℤ) = (q : ℤ) by rw [hk_eq, Int.mul_ediv_cancel_left _ hmZ],
        show k.toNat / m = q by rw [hq, Nat.mul_div_cancel_left _ hm_pos]]
    · have hndZ : ¬ (m : ℤ) ∣ k := fun ⟨q, hq⟩ ↦ hdvd ⟨q.toNat, by
        have hq0 : 0 ≤ q := nonneg_of_mul_nonneg_right (hq ▸ hk0) (Int.natCast_pos.mpr hm_pos)
        rw [hq, Int.toNat_mul (Int.natCast_nonneg m) hq0, Int.toNat_natCast]⟩
      simp [hdvd, hndZ]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim]
    by_cases hdvdZ : (m : ℤ) ∣ k
    · obtain ⟨q, rfl⟩ := hdvdZ
      simp [show (m : ℤ) ∣ (m : ℤ) * q from ⟨q, rfl⟩, Int.mul_ediv_cancel_left q hmZ,
        show ¬ 0 ≤ q from fun hq0 ↦ hk0 (mul_nonneg (Int.natCast_nonneg m) hq0)]
    · simp [hdvdZ]

theorem amiceFrobeniusLift_mem_closure (m : ℕ) (hm : m ≠ 0) (σ : K →+* K)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (f : AnalyticElement K) :
    amiceFrobeniusLift m hm σ hσ f.val ∈ closure (Set.range (AmiceRing.ofRatFunc (K := K))) := by
  have hcont : Continuous (amiceFrobeniusLift m hm σ hσ) :=
    (Isometry.of_dist_eq fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_amiceFrobeniusLift]).continuous
  refine closure_mono (fun _ ↦ ?_)
    (image_closure_subset_closure_image hcont ⟨f.val, f.property, rfl⟩)
  rintro ⟨_, ⟨r, rfl⟩, rfl⟩
  let Q' : K[X] := Polynomial.expand K m (r.denom.map σ)
  let P' : K[X] := Polynomial.expand K m (r.num.map σ)
  have hQ' : Q' ≠ 0 := (Polynomial.expand_ne_zero (Nat.pos_of_ne_zero hm)).mpr
    ((Polynomial.map_ne_zero_iff σ.injective).mpr r.denom_ne_zero)
  have hmul_r : AmiceRing.ofPolynomial r.denom * AmiceRing.ofRatFunc r =
      AmiceRing.ofPolynomial r.num := by
    conv_lhs => rhs; rw [← r.num_div_denom]
    exact AmiceRing.ofRatFunc_div_mul_ofPolynomial r.num r.denom_ne_zero
  refine ⟨algebraMap K[X] (RatFunc K) P' / algebraMap K[X] (RatFunc K) Q', ?_⟩
  apply mul_left_cancel₀ (AmiceRing.isUnit_ofPolynomial hQ').ne_zero
  rw [AmiceRing.ofRatFunc_div_mul_ofPolynomial P' hQ']
  calc AmiceRing.ofPolynomial P'
      = amiceFrobeniusLift m hm σ hσ (AmiceRing.ofPolynomial r.denom * AmiceRing.ofRatFunc r) := by
          rw [hmul_r, amiceFrobeniusLift_ofPolynomial]
    _ = AmiceRing.ofPolynomial Q' * amiceFrobeniusLift m hm σ hσ (AmiceRing.ofRatFunc r) := by
          rw [map_mul, amiceFrobeniusLift_ofPolynomial]

/-- Isometric Frobenius-type ring endomorphism on `AnalyticElement K` sending
$\sum_{n \in \mathbb{Z}} a_n Z^n \mapsto \sum_{n \in \mathbb{Z}} \sigma(a_n) Z^{n p}$. -/
noncomputable def frobeniusLift (p : ℕ) (hp : p ≠ 0) (σ : K →+* K)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) : AnalyticElement K →+* AnalyticElement K where
  toFun f := ⟨amiceFrobeniusLift p hp σ hσ f.val, amiceFrobeniusLift_mem_closure p hp σ hσ f⟩
  map_one' := ext (map_one _)
  map_mul' f g := ext (map_mul _ f.val g.val)
  map_zero' := ext (map_zero _)
  map_add' f g := ext (map_add _ f.val g.val)

@[simp] theorem coeff_val_frobeniusLift (p : ℕ) (hp : p ≠ 0) (σ : K →+* K)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (f : AnalyticElement K) (k : ℤ) :
    (frobeniusLift p hp σ hσ f).val.coeff k =
      if (p : ℤ) ∣ k then σ (f.val.coeff (k / (p : ℤ))) else 0 := rfl

theorem coeff_toAmice_frobeniusLift (p : ℕ) (hp : p ≠ 0) (σ : K →+* K)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (f : AnalyticElement K) (k : ℤ) :
    (toAmice (frobeniusLift p hp σ hσ f)).coeff k =
      if (p : ℤ) ∣ k then σ ((toAmice f).coeff (k / (p : ℤ))) else 0 := rfl

@[simp] theorem norm_frobeniusLift (p : ℕ) (hp : p ≠ 0) (σ : K →+* K)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (f : AnalyticElement K) : ‖frobeniusLift p hp σ hσ f‖ = ‖f‖ :=
  norm_amiceFrobeniusLift p hp σ hσ f.val

theorem isometry_frobeniusLift (p : ℕ) (hp : p ≠ 0) (σ : K →+* K) (hσ : ∀ x, ‖σ x‖ = ‖x‖) :
    Isometry (frobeniusLift p hp σ hσ) :=
  Isometry.of_dist_eq fun f g ↦ by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_frobeniusLift]

/-- Isometric monomial substitution $K$-algebra endomorphism $Z \mapsto Z^m$ ($m \ge 1$) on
`AnalyticElement K`. -/
noncomputable def expand (m : ℕ) (hm : m ≠ 0) : AnalyticElement K →ₐ[K] AnalyticElement K where
  toFun := frobeniusLift m hm (RingHom.id K) fun _ ↦ rfl
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := ext <| AmiceRing.ext fun k ↦ by
    change (toAmice (frobeniusLift m hm (RingHom.id K) (fun _ ↦ rfl)
      (algebraMap K (AnalyticElement K) c))).coeff k = (algebraMap K (AmiceRing K) c).coeff k
    rw [coeff_toAmice_frobeniusLift, RingHom.id_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · by_cases hd : (m : ℤ) ∣ k
      · obtain ⟨q, rfl⟩ := hd
        simp [show (m : ℤ) ∣ (m : ℤ) * q from ⟨q, rfl⟩,
          Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hm),
          show q ≠ 0 from fun h0 ↦ hk (by simp [h0]), hk]
      · simp [hd, hk]

@[simp] theorem coeff_val_expand (m : ℕ) (hm : m ≠ 0) (f : AnalyticElement K) (k : ℤ) :
    (expand m hm f).val.coeff k =
      if (m : ℤ) ∣ k then f.val.coeff (k / (m : ℤ)) else 0 := rfl

theorem coeff_toAmice_expand (m : ℕ) (hm : m ≠ 0) (f : AnalyticElement K) (k : ℤ) :
    (toAmice (expand m hm f)).coeff k =
      if (m : ℤ) ∣ k then (toAmice f).coeff (k / (m : ℤ)) else 0 := rfl

@[simp] theorem norm_expand (m : ℕ) (hm : m ≠ 0) (f : AnalyticElement K) : ‖expand m hm f‖ = ‖f‖ :=
  norm_frobeniusLift m hm (RingHom.id K) (fun _ ↦ rfl) f

theorem isometry_expand (m : ℕ) (hm : m ≠ 0) : Isometry (expand (K := K) m hm) :=
  isometry_frobeniusLift m hm (RingHom.id K) fun _ ↦ rfl

end AnalyticElement

end LaurentSeries

namespace RatFunc

/-- The `K`-subalgebra $K_0(X) \subseteq \mathrm{RatFunc}\,K$ of rational functions expressible as
$A / B$ with $A, B \in K[X]$ such that $B$ has no roots in
$\{x \in L \mid \lVert x \rVert < 1\}$. -/
noncomputable def isRegularOnOpenUnitDiscSubalgebra (K : Type u) (L : Type v)
    [Field K] [NormedField L] [Algebra K L] : Subalgebra K (RatFunc K) where
  carrier := {r : RatFunc K | ∃ A B : K[X],
    (∀ x : L, ‖x‖ < 1 → Polynomial.aeval x B ≠ 0) ∧
    r = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B}
  mul_mem' := by
    rintro _ _ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
    exact ⟨A₁ * A₂, B₁ * B₂, fun x hx ↦ by rw [map_mul]; exact mul_ne_zero (hB₁ x hx) (hB₂ x hx),
      by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, fun _ _ ↦ by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
    have hB₁0 : B₁ ≠ 0 := fun h0 ↦ hB₁ 0 (by simp) (by simp [h0])
    have hB₂0 : B₂ ≠ 0 := fun h0 ↦ hB₂ 0 (by simp) (by simp [h0])
    refine ⟨A₁ * B₂ + B₁ * A₂, B₁ * B₂, fun x hx ↦ ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero (hB₁ x hx) (hB₂ x hx)
    · rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hB₁0) (RatFunc.algebraMap_ne_zero hB₂0),
        map_add, map_mul, map_mul, map_mul]
  zero_mem' := ⟨0, 1, fun _ _ ↦ by simp, by simp⟩
  algebraMap_mem' c := ⟨Polynomial.C c, 1, fun _ _ ↦ by simp, by simp [RatFunc.algebraMap_C]⟩

/-- A rational function belongs to `isRegularOnOpenUnitDiscSubalgebra K L` if and only if its
normalized monic denominator `r.denom` has no roots in $\{x \in L \mid \lVert x \rVert < 1\}$. -/
theorem mem_isRegularOnOpenUnitDiscSubalgebra_iff_denom {K : Type u} {L : Type v}
    [Field K] [NormedField L] [Algebra K L] (r : RatFunc K) :
    r ∈ isRegularOnOpenUnitDiscSubalgebra K L ↔
      ∀ x : L, ‖x‖ < 1 → Polynomial.aeval x r.denom ≠ 0 := by
  refine ⟨?_, fun hr ↦ ⟨r.num, r.denom, hr, r.num_div_denom.symm⟩⟩
  rintro ⟨A, B, hB, hr⟩ x hx
  obtain ⟨S, rfl⟩ := (RatFunc.denom_dvd (fun h0 ↦ hB 0 (by simp) (by simp [h0]))).mpr ⟨A, hr⟩
  exact fun h0 ↦ hB x hx (by rw [map_mul, h0, zero_mul])

end RatFunc

namespace LaurentSeries

section OpenDiscAndMittagLeffler

/-- If $B \in K[X]$ has no roots in the open unit disc of an algebraically closed ultrametric
extension $L / K$ with isometric inclusion, then $B$ attains its unit-radius Gauss norm at
degree $0$. -/
theorem norm_coeff_zero_eq_gaussNorm_of_aeval_ne_zero {K : Type u} {L : Type v}
    [NormedField K] [NormedField L] [IsUltrametricDist L] [IsAlgClosed L]
    [Algebra K L] (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) {B : K[X]}
    (hB : ∀ x : L, ‖x‖ < 1 → Polynomial.aeval x B ≠ 0) :
    ‖B.coeff 0‖ =
      B.gaussNorm (NormMulClass.isAbsoluteValue_norm (α := K)).toAbsoluteValue 1 := by
  let vK := (NormMulClass.isAbsoluteValue_norm (α := K)).toAbsoluteValue
  let vL := (NormMulClass.isAbsoluteValue_norm (α := L)).toAbsoluteValue
  have hnaL : IsNonarchimedean vL := fun x y ↦ IsUltrametricDist.norm_add_le_max x y
  have aux : ∀ (d : ℕ) (P : L[X]), P.natDegree = d → (∀ x : L, ‖x‖ < 1 → P.eval x ≠ 0) →
      ‖P.coeff 0‖ = P.gaussNorm vL 1 := by
    intro d; induction d with
    | zero =>
      intro P hd _; rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.gaussNorm_C]; simp [vL]
    | succ d ih =>
      intro P hd hP
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P fun h0 ↦
        Nat.succ_ne_zero d (hd.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0))
      have hα_ge : 1 ≤ ‖α‖ := not_lt.mp fun hlt ↦ hP α hlt hα
      obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hα
      have hQ0 : Q ≠ 0 := fun h0 ↦ by simp [h0] at hPQ; simp [hPQ] at hd
      have hQd : Q.natDegree = d := by
        have h1 := congrArg Polynomial.natDegree hPQ
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hQ0,
          Polynomial.natDegree_X_sub_C, hd] at h1; omega
      have hlin : (Polynomial.X - Polynomial.C α).gaussNorm vL 1 = ‖α‖ := by
        refine le_antisymm ?_ ?_
        · rw [← Polynomial.gaussNorm_coe_powerSeries vL _ zero_le_one, PowerSeries.gaussNorm_eq]
          refine ciSup_le fun i ↦ ?_
          simp only [Polynomial.coeff_coe, one_pow, mul_one, vL,
            IsAbsoluteValue.toAbsoluteValue_apply]
          rcases i with _ | _ | i
          · rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
              norm_neg]
          · rw [Polynomial.coeff_sub, show 0 + 1 = 1 from rfl, Polynomial.coeff_X_one,
              Polynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim, sub_zero,
              norm_one]; exact hα_ge
          · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]; simp
        · have h0 := Polynomial.le_gaussNorm vL (Polynomial.X - Polynomial.C α) zero_le_one 0
          simpa [vL, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]
            using h0
      rw [hPQ, Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, zero_sub, norm_mul, norm_neg,
        Polynomial.gaussNorm_mul hnaL one_pos, hlin,
        ih Q hQd fun x hx hQx ↦ hP x hx (by rw [hPQ, Polynomial.eval_mul, hQx, mul_zero])]
  let BL : L[X] := B.map (algebraMap K L)
  have hgauss_eq : BL.gaussNorm vL 1 = B.gaussNorm vK 1 := by
    rw [← Polynomial.gaussNorm_coe_powerSeries vL _ zero_le_one,
      ← Polynomial.gaussNorm_coe_powerSeries vK _ zero_le_one,
      PowerSeries.gaussNorm_eq, PowerSeries.gaussNorm_eq]
    congr 1; ext i; simp [BL, vL, vK, hKL]
  have hc0 : ‖BL.coeff 0‖ = ‖B.coeff 0‖ := by simp [BL, hKL]
  rw [← hc0, ← hgauss_eq]
  exact aux BL.natDegree BL rfl fun x hx ↦ by
    rw [show BL.eval x = Polynomial.aeval x B from Polynomial.eval_map_algebraMap B x]
    exact hB x hx

/-- The `K`-subalgebra $E_{0, K} \subseteq E_K$ of open-disc analytic elements, defined as the
topological closure of the image of `RatFunc.isRegularOnOpenUnitDiscSubalgebra K L`. -/
noncomputable def DiscAnalyticElement (K : Type u) (L : Type v)
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [Algebra K L] : Subalgebra K (AnalyticElement K) :=
  ((RatFunc.isRegularOnOpenUnitDiscSubalgebra K L).map
    (AnalyticElement.ofRatFunc (K := K))).topologicalClosure

private lemma coeff_ofRatFunc_eq_zero_of_mem_openUnitDisc {K : Type u} {L : Type v}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [IsAlgClosed L] [Algebra K L]
    (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) {r : RatFunc K}
    (hr : r ∈ RatFunc.isRegularOnOpenUnitDiscSubalgebra K L) {n : ℤ} (hn : n < 0) :
    (AmiceRing.ofRatFunc r).coeff n = 0 := by
  have hnorm0 := norm_coeff_zero_eq_gaussNorm_of_aeval_ne_zero hKL
    ((RatFunc.mem_isRegularOnOpenUnitDiscSubalgebra_iff_denom r).mp hr)
  have hf_mem : AmiceRing.ofPolynomial r.denom ∈ (AmiceRing.ofBoundedPowerSeries (K := K)).range :=
    (AmiceRing.mem_range_ofBoundedPowerSeries_iff _).mpr fun k hk ↦ by
      simp [AmiceRing.coeff_ofPolynomial, not_le.mpr hk]
  have hf_ne := (AmiceRing.isUnit_ofPolynomial r.denom_ne_zero).ne_zero
  obtain ⟨g, hg_mem, hmul⟩ := AmiceRing.isUnit_and_inv_mem_range_of_norm_coeff_zero_eq_norm
    hf_mem hf_ne (by simpa [AmiceRing.coeff_ofPolynomial, AmiceRing.norm_ofPolynomial] using hnorm0)
  have hprod : AmiceRing.ofRatFunc r = AmiceRing.ofPolynomial r.num * g := by
    apply mul_left_cancel₀ hf_ne
    have hmul_r : AmiceRing.ofPolynomial r.denom * AmiceRing.ofRatFunc r =
        AmiceRing.ofPolynomial r.num := by
      conv_lhs => rhs; rw [← r.num_div_denom]
      exact AmiceRing.ofRatFunc_div_mul_ofPolynomial r.num r.denom_ne_zero
    rw [hmul_r, mul_left_comm, hmul, mul_one]
  have hnum_mem : AmiceRing.ofPolynomial r.num ∈ (AmiceRing.ofBoundedPowerSeries (K := K)).range :=
    (AmiceRing.mem_range_ofBoundedPowerSeries_iff _).mpr fun k hk ↦ by
      simp [AmiceRing.coeff_ofPolynomial, not_le.mpr hk]
  exact (AmiceRing.mem_range_ofBoundedPowerSeries_iff _).mp
    (hprod ▸ (AmiceRing.ofBoundedPowerSeries (K := K)).range.mul_mem hnum_mem hg_mem) n hn

private lemma irreducible_roots_eq_spectralValue {K : Type u} {L : Type v}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [Algebra K L]
    (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) {q : K[X]} (hqm : q.Monic) (hqi : Irreducible q)
    {x : L} (hx : Polynomial.aeval x q = 0) : ‖x‖ = spectralValue q := by
  let E := IntermediateField.adjoin K ({x} : Set L)
  have hint : IsIntegral K x := ⟨q, hqm, hx⟩
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  let fE := (NormMulClass.isAbsoluteValue_norm (α := L)).toAbsoluteValue.comp E.val.injective
  have hsp := spectralNorm_unique_field_norm_ext (f := fE) (fun k ↦ hKL k) y
  have hmin : minpoly K x = q := (minpoly.eq_of_irreducible_of_monic hqi hx hqm).symm
  calc ‖x‖ = fE y := rfl
    _ = spectralNorm K E y := hsp
    _ = spectralNorm K L x := spectralNorm.eq_of_tower y
    _ = spectralValue q := by simp [spectralNorm, hmin]

private lemma irreducible_roots_same_side {K : Type u} {L : Type v}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [Algebra K L]
    (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) {q : K[X]} (hqm : q.Monic) (hqi : Irreducible q) :
    (∀ x : L, Polynomial.aeval x q = 0 → ‖x‖ < 1) ∨
      (∀ x : L, Polynomial.aeval x q = 0 → 1 ≤ ‖x‖) := by
  by_cases htriv : ∀ c : K, c ≠ 0 → ‖c‖ = 1
  · by_cases hq0 : q.coeff 0 = 0
    · left; intro x hx
      obtain ⟨u, rfl⟩ := Polynomial.X_dvd_iff.mpr hq0
      have hu : IsUnit u := (hqi.isUnit_or_isUnit rfl).resolve_left Polynomial.not_isUnit_X
      have hu1 := Polynomial.eq_one_of_monic_natDegree_zero
        (Polynomial.monic_X.of_mul_monic_left hqm) (Polynomial.natDegree_eq_zero_of_isUnit hu)
      rw [hu1, mul_one, Polynomial.aeval_X] at hx; simp [hx]
    · right; intro x hx; by_contra hlt; push Not at hlt
      have heval : Polynomial.aeval x q = algebraMap K L (q.coeff 0) +
          ∑ i ∈ (Finset.range (q.natDegree + 1)).erase 0, algebraMap K L (q.coeff i) * x ^ i := by
        rw [Polynomial.aeval_eq_sum_range, ← Finset.insert_erase
          (Finset.mem_range.mpr (Nat.succ_pos q.natDegree)),
          Finset.sum_insert (Finset.notMem_erase _ _)]; simp [Algebra.smul_def]
      have hsum_eq : algebraMap K L (q.coeff 0) =
          -∑ i ∈ (Finset.range (q.natDegree + 1)).erase 0, algebraMap K L (q.coeff i) * x ^ i := by
        rw [hx] at heval; linear_combination -heval
      have h1 : ‖algebraMap K L (q.coeff 0)‖ = 1 := by rw [hKL, htriv _ hq0]
      have hle : ‖-∑ i ∈ (Finset.range (q.natDegree + 1)).erase 0,
          algebraMap K L (q.coeff i) * x ^ i‖ ≤ ‖x‖ := by
        rw [norm_neg]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun i hi ↦ ?_
        rw [norm_mul, hKL, norm_pow]
        by_cases hci : q.coeff i = 0
        · simp [hci]
        · rw [htriv _ hci, one_mul]
          exact pow_le_of_le_one (norm_nonneg x) hlt.le (Finset.ne_of_mem_erase hi)
      linarith [hsum_eq ▸ h1]
  · push Not at htriv; obtain ⟨c₀, hc₀, hc1⟩ := htriv
    have hnt : ∃ c : K, 1 < ‖c‖ := by
      rcases lt_or_gt_of_ne hc1 with hlt | hgt
      · exact ⟨c₀⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hc₀)).mpr hlt⟩
      · exact ⟨c₀, hgt⟩
    let instNT : NontriviallyNormedField K := { ‹NormedField K› with non_trivial := hnt }
    have hnorm_eq (x : L) (hx : Polynomial.aeval x q = 0) : ‖x‖ = spectralValue q :=
      @irreducible_roots_eq_spectralValue K L instNT _ _ _ _ hKL q hqm hqi x hx
    by_cases hsv : spectralValue q < 1
    · exact Or.inl fun x hx ↦ (hnorm_eq x hx).trans_lt hsv
    · exact Or.inr fun x hx ↦ (not_lt.mp hsv).trans_eq (hnorm_eq x hx).symm

private lemma exists_in_out_factorization {K : Type u} {L : Type v}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [Algebra K L]
    (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) :
    ∀ (d : ℕ) (Q : K[X]), Q.natDegree = d → Q.Monic →
      ∃ Q_in Q_out : K[X], Q_in.Monic ∧ Q_out.Monic ∧ IsCoprime Q_in Q_out ∧ Q = Q_in * Q_out ∧
        (∀ x : L, Polynomial.aeval x Q_in = 0 → ‖x‖ < 1) ∧
        (∀ x : L, ‖x‖ < 1 → Polynomial.aeval x Q_out ≠ 0) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q hd hQm
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hQm hd]
      exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one, isCoprime_one_left,
        (mul_one 1).symm, fun _ h ↦ by simp at h, fun _ _ ↦ by simp⟩
    · by_cases hall_out : ∀ x : L, ‖x‖ < 1 → Polynomial.aeval x Q ≠ 0
      · exact ⟨1, Q, Polynomial.monic_one, hQm, isCoprime_one_left, (one_mul Q).symm,
          fun _ h ↦ by simp at h, hall_out⟩
      · push Not at hall_out; obtain ⟨α, hα_lt, hα_root⟩ := hall_out
        have hint : IsIntegral K α := ⟨Q, hQm, hα_root⟩
        let q : K[X] := minpoly K α
        have hqm : q.Monic := minpoly.monic hint
        have hqi : Irreducible q := minpoly.irreducible hint
        have hq_deg : 0 < q.natDegree := minpoly.natDegree_pos hint
        have hq_in : ∀ x : L, Polynomial.aeval x q = 0 → ‖x‖ < 1 :=
          (irreducible_roots_same_side hKL hqm hqi).resolve_right fun hge ↦
            hα_lt.not_ge (hge α (minpoly.aeval K α))
        have hfind : ∀ m : ℕ, ¬ q ^ (m + 1) ∣ Q →
            ∃ k : ℕ, 1 ≤ k ∧ q ^ k ∣ Q ∧ ¬ q ^ (k + 1) ∣ Q := by
          intro m; induction m with
          | zero => intro hnd; exact absurd (by simpa using minpoly.dvd K α hα_root) hnd
          | succ m ihm =>
            intro hnd
            by_cases hdvd : q ^ (m + 1) ∣ Q
            · exact ⟨m + 1, Nat.succ_pos m, hdvd, hnd⟩
            · exact ihm hdvd
        obtain ⟨k, hk, ⟨Q₁, hQQ₁⟩, hnot_dvd2⟩ := hfind d fun hdvd ↦ by
          have hle := Polynomial.natDegree_le_of_dvd hdvd hQm.ne_zero
          rw [hqm.natDegree_pow, hd] at hle; nlinarith
        have hQ₁m : Q₁.Monic := (hqm.pow k).of_mul_monic_left (hQQ₁ ▸ hQm)
        have hcop_q_Q₁ : IsCoprime (q ^ k) Q₁ :=
          (hqi.coprime_iff_not_dvd.mpr fun ⟨S, hS⟩ ↦
            hnot_dvd2 ⟨S, by rw [hQQ₁, hS, pow_succ]; ring⟩).pow_left
        have hQ₁_deg : Q₁.natDegree < d := by
          have hsum := congrArg Polynomial.natDegree hQQ₁
          rw [Polynomial.natDegree_mul (hqm.pow k).ne_zero hQ₁m.ne_zero, hqm.natDegree_pow,
            hd] at hsum; nlinarith
        obtain ⟨Q_in', Q_out, hQin'm, hQoutm, hcop', hQ₁_eq, hQin'_roots, hQout_roots⟩ :=
          ih Q₁.natDegree hQ₁_deg Q₁ rfl hQ₁m
        refine ⟨q ^ k * Q_in', Q_out, (hqm.pow k).mul hQin'm, hQoutm,
          (IsCoprime.of_mul_right_right (hQ₁_eq ▸ hcop_q_Q₁)).mul_left hcop',
          by rw [hQQ₁, hQ₁_eq, mul_assoc], fun x hx ↦ ?_, hQout_roots⟩
        rw [map_mul, mul_eq_zero] at hx; rcases hx with hxk | hxin
        · rw [map_pow, pow_eq_zero_iff (Nat.one_le_iff_ne_zero.mp hk)] at hxk; exact hq_in x hxk
        · exact hQin'_roots x hxin

private noncomputable def amiceInvLinear {L : Type v} [NormedField L] [IsUltrametricDist L]
    (α : L) (hα : ‖α‖ < 1) : AmiceRing L where
  coeff n := if n < 0 then α ^ (-n - 1).toNat else 0
  tendsto_neg_coeff := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα) ε hε
    refine ⟨N + 1, fun m hm ↦ ?_⟩
    rw [dist_zero_right, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
      show (- -(m : ℤ) - 1).toNat = m - 1 by omega, norm_pow]
    simpa [dist_zero_right] using hN (m - 1) (by omega)
  bddAbove_norm_coeff := ⟨1, Set.forall_mem_range.mpr fun n ↦ by
    split_ifs; · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg α) hα.le
    · simp⟩

private lemma mul_amiceInvLinear {L : Type v} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] (α : L) (hα : ‖α‖ < 1) :
    AmiceRing.ofPolynomial (Polynomial.X - Polynomial.C α) * amiceInvLinear α hα = 1 := by
  rw [map_sub, AmiceRing.ofPolynomial_X, AmiceRing.ofPolynomial_C, AmiceRing.algebraMap_def,
    sub_mul, AmiceRing.ext_iff]; intro n
  rw [AmiceRing.coeff_sub, AmiceRing.coeff_Z_mul, AmiceRing.coeff_mul,
    tsum_eq_single 0 (fun k hk ↦ by rw [AmiceRing.coeff_monomial_of_ne hk, zero_mul]),
    AmiceRing.coeff_monomial_self, sub_zero, AmiceRing.coeff_one]
  dsimp [amiceInvLinear]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn : n < 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hn).elim, ite_eq_right_iff.mpr fun h ↦ (hn0 h).elim,
        show (-(n - 1) - 1).toNat = (-n - 1).toNat + 1 by omega, pow_succ', sub_self]
    · simp [hn0, hn, show ¬ n - 1 < 0 by omega]

private lemma coeff_inv_ofPolynomial_in_eq_zero {L : Type v} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [IsAlgClosed L] :
    ∀ (d : ℕ) (P : L[X]), P.natDegree = d → P.Monic → (∀ x : L, P.eval x = 0 → ‖x‖ < 1) →
      ∃ g : AmiceRing L, AmiceRing.ofPolynomial P * g = 1 ∧
        ∀ n : ℤ, -(d : ℤ) < n → g.coeff n = 0 := by
  intro d; induction d with
  | zero =>
    intro P hd hPm _; rw [Polynomial.eq_one_of_monic_natDegree_zero hPm hd]
    exact ⟨1, by simp, fun n hn ↦ by
      rw [AmiceRing.coeff_one]; exact ite_eq_right_iff.mpr fun h0 ↦ (by omega : False).elim⟩
  | succ d ih =>
    intro P hd hPm hProots
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P fun h0 ↦
      Nat.succ_ne_zero d (hd.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0))
    have hα_lt : ‖α‖ < 1 := hProots α hα
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hα
    have hQm : Q.Monic := (Polynomial.monic_X_sub_C α).of_mul_monic_left (hPQ ▸ hPm)
    have hQd : Q.natDegree = d := by
      have h1 := congrArg Polynomial.natDegree hPQ
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hQm.ne_zero,
        Polynomial.natDegree_X_sub_C, hd] at h1; omega
    obtain ⟨gQ, hgQ_mul, hgQ_zero⟩ := ih Q hQd hQm fun x hx ↦
      hProots x (by rw [hPQ, Polynomial.eval_mul, hx, mul_zero])
    refine ⟨amiceInvLinear α hα_lt * gQ, ?_, fun n hn ↦ ?_⟩
    · rw [hPQ, map_mul]
      calc (AmiceRing.ofPolynomial (Polynomial.X - Polynomial.C α) * AmiceRing.ofPolynomial Q) *
            (amiceInvLinear α hα_lt * gQ)
          = (AmiceRing.ofPolynomial (Polynomial.X - Polynomial.C α) * amiceInvLinear α hα_lt) *
              (AmiceRing.ofPolynomial Q * gQ) := by ring
        _ = 1 := by rw [mul_amiceInvLinear, hgQ_mul, mul_one]
    · rw [AmiceRing.coeff_mul]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
      by_cases hk : k < 0
      · rw [hgQ_zero (n - k) (by omega), mul_zero]
      · simp [amiceInvLinear, hk]

private lemma coeff_ofRatFunc_in_eq_zero_of_nonneg {K : Type u} {L : Type v}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) {R Q : K[X]} (hQm : Q.Monic)
    (hQroots : ∀ x : L, Polynomial.aeval x Q = 0 → ‖x‖ < 1)
    (hR : R = 0 ∨ R.natDegree < Q.natDegree) {n : ℤ} (hn : 0 ≤ n) :
    (AmiceRing.ofRatFunc (algebraMap K[X] (RatFunc K) R /
      algebraMap K[X] (RatFunc K) Q)).coeff n = 0 := by
  rcases hR with rfl | hRdeg
  · simp
  let φ : K →+* L := algebraMap K L
  let QL : L[X] := Q.map φ
  have hQLm : QL.Monic := hQm.map φ
  have hQLd : QL.natDegree = Q.natDegree := hQm.natDegree_map φ
  obtain ⟨gL, hgL_mul, hgL_zero⟩ := coeff_inv_ofPolynomial_in_eq_zero QL.natDegree QL rfl hQLm
    fun x hx ↦ hQroots x (by rwa [show QL.eval x = Polynomial.aeval x Q from
      Polynomial.eval_map_algebraMap Q x] at hx)
  let r : RatFunc K := algebraMap K[X] (RatFunc K) R / algebraMap K[X] (RatFunc K) Q
  have hrel : AmiceRing.map φ hKL (AmiceRing.ofRatFunc r) =
      AmiceRing.ofPolynomial (R.map φ) * gL := by
    apply mul_left_cancel₀ (AmiceRing.isUnit_ofPolynomial hQLm.ne_zero).ne_zero
    calc AmiceRing.ofPolynomial QL * AmiceRing.map φ hKL (AmiceRing.ofRatFunc r)
        = AmiceRing.map φ hKL (AmiceRing.ofPolynomial Q * AmiceRing.ofRatFunc r) := by
            rw [map_mul, AmiceRing.map_ofPolynomial]
      _ = AmiceRing.ofPolynomial (R.map φ) := by
            rw [AmiceRing.ofRatFunc_div_mul_ofPolynomial R hQm.ne_zero, AmiceRing.map_ofPolynomial]
      _ = AmiceRing.ofPolynomial QL * (AmiceRing.ofPolynomial (R.map φ) * gL) := by
            rw [mul_left_comm, hgL_mul, mul_one]
  apply φ.injective
  rw [map_zero, ← AmiceRing.coeff_map φ hKL (AmiceRing.ofRatFunc r) n, hrel, AmiceRing.coeff_mul]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  by_cases hk0 : 0 ≤ k
  · by_cases hkd : k.toNat < Q.natDegree
    · rw [hgL_zero (n - k) (by rw [hQLd]; omega), mul_zero]
    · simp [AmiceRing.coeff_ofPolynomial, hk0, Polynomial.coeff_eq_zero_of_natDegree_lt
        (Polynomial.natDegree_map_le.trans_lt (hRdeg.trans_le (not_lt.mp hkd)))]
  · simp [AmiceRing.coeff_ofPolynomial, hk0]

/-- **Mittag-Leffler characterization of open-disc analytic elements**: over a complete
ultrametric field `K` with an isometric algebraically closed complete extension `L / K`, an
analytic element `f : AnalyticElement K` belongs to `DiscAnalyticElement K L` if and only if all
of its negative-degree Laurent coefficients vanish. -/
theorem mem_discAnalyticElement_iff {K : Type u} {L : Type v}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) (f : AnalyticElement K) :
    f ∈ DiscAnalyticElement K L ↔ ∀ n : ℤ, n < 0 → (AnalyticElement.toAmice f).coeff n = 0 := by
  rw [← SetLike.mem_coe, DiscAnalyticElement, Subalgebra.topologicalClosure_coe,
    Subalgebra.coe_map]
  refine ⟨fun hf n hn ↦ closure_minimal (by rintro _ ⟨r, hr, rfl⟩; exact
      coeff_ofRatFunc_eq_zero_of_mem_openUnitDisc hKL hr hn)
    (isClosed_eq ((AmiceRing.continuous_coeff n).comp
      AnalyticElement.isometry_toAmice.continuous) continuous_const) hf, fun hf ↦ ?_⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨r, hr_dist⟩ := Metric.mem_closure_range_iff.mp
    (AnalyticElement.denseRange_ofRatFunc f) ε hε
  obtain ⟨Q_in, Q_out, hQin_m, hQout_m, hcop, hQ_eq, hQin_roots, hQout_roots⟩ :=
    exists_in_out_factorization hKL r.denom.natDegree r.denom rfl r.monic_denom
  obtain ⟨U, V, hUV⟩ := hcop.symm
  let S : K[X] := (r.num * U) /ₘ Q_in
  let R_in : K[X] := (r.num * U) %ₘ Q_in
  have hdiv : Q_in * S + R_in = r.num * U :=
    (add_comm (Q_in * S) R_in).trans (Polynomial.modByMonic_add_div (r.num * U) Q_in)
  have hRin_deg : R_in = 0 ∨ R_in.natDegree < Q_in.natDegree := by
    by_cases hR0 : R_in = 0
    · exact Or.inl hR0
    · exact Or.inr (Polynomial.natDegree_modByMonic_lt _ hQin_m fun h1 ↦ hR0 (by simp [R_in, h1]))
  let A_out : K[X] := r.num * V + S * Q_out
  let r_in : RatFunc K := algebraMap K[X] (RatFunc K) R_in / algebraMap K[X] (RatFunc K) Q_in
  let r_out : RatFunc K := algebraMap K[X] (RatFunc K) A_out / algebraMap K[X] (RatFunc K) Q_out
  have hr_decomp : r = r_in + r_out := by
    have hnum : R_in * Q_out + Q_in * A_out = r.num := calc
      R_in * Q_out + Q_in * (r.num * V + S * Q_out)
        = (Q_in * S + R_in) * Q_out + r.num * (V * Q_in) := by ring
      _ = r.num * (U * Q_out + V * Q_in) := by rw [hdiv]; ring
      _ = r.num := by rw [hUV, mul_one]
    conv_lhs => rw [← r.num_div_denom, hQ_eq, map_mul]
    dsimp [r_in, r_out]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hQin_m.ne_zero)
      (RatFunc.algebraMap_ne_zero hQout_m.ne_zero), ← hnum, map_add, map_mul, map_mul]
  have hrout_mem : r_out ∈ RatFunc.isRegularOnOpenUnitDiscSubalgebra K L :=
    ⟨A_out, Q_out, hQout_roots, rfl⟩
  refine ⟨AnalyticElement.ofRatFunc r_out, ⟨r_out, hrout_mem, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← AnalyticElement.norm_toAmice, map_sub, AnalyticElement.toAmice_ofRatFunc]
  refine lt_of_le_of_lt (AmiceRing.norm_le_iff.mpr fun n ↦ ?_) hr_dist
  rw [AmiceRing.coeff_sub]
  by_cases hn : 0 ≤ n
  · have hcin := coeff_ofRatFunc_in_eq_zero_of_nonneg hKL hQin_m hQin_roots hRin_deg hn
    have heq : (AnalyticElement.toAmice f).coeff n - (AmiceRing.ofRatFunc r_out).coeff n =
        (AnalyticElement.toAmice (f - AnalyticElement.ofRatFunc r)).coeff n := by
      rw [map_sub, AnalyticElement.toAmice_ofRatFunc, hr_decomp, map_add, AmiceRing.coeff_sub,
        AmiceRing.coeff_add, hcin, zero_add]
    rw [heq, dist_eq_norm]; exact AmiceRing.norm_coeff_le_norm _ n
  · rw [hf n (not_le.mp hn),
      coeff_ofRatFunc_eq_zero_of_mem_openUnitDisc hKL hrout_mem (not_le.mp hn), sub_zero,
      norm_zero]; exact dist_nonneg

namespace DiscAnalyticElement

/-- Auxiliary residue-zero Cartier operator on `AmiceRing K` truncated to nonnegative degrees. -/
noncomputable def amiceCartier {K : Type u} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (f : AmiceRing K) : AmiceRing K where
  coeff n := if 0 ≤ n then f.coeff ((p : ℤ) * n) else 0
  tendsto_neg_coeff := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [ite_eq_right_iff.mpr fun h ↦ (by omega : False).elim]
  bddAbove_norm_coeff := ⟨‖f‖, Set.forall_mem_range.mpr fun n ↦ by
    split_ifs; · exact AmiceRing.norm_coeff_le_norm f _
    · exact norm_zero.trans_le (norm_nonneg f)⟩

private lemma norm_amiceCartier_le {K : Type u} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (f : AmiceRing K) : ‖amiceCartier p f‖ ≤ ‖f‖ :=
  AmiceRing.norm_le_iff.mpr fun n ↦ by
    dsimp [amiceCartier]; split_ifs
    · exact AmiceRing.norm_coeff_le_norm f _
    · exact norm_zero.trans_le (norm_nonneg f)

private lemma powerSeries_expand_coe {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0) (P : R[X]) :
    PowerSeries.expand p hp (P : R⟦X⟧) = ((Polynomial.expand R p P : R[X]) : R⟦X⟧) := by
  ext n; rw [PowerSeries.coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_expand (Nat.pos_of_ne_zero hp)]

private lemma exists_expand_multiple_openUnitDisc {K : Type u} {L : Type v}
    [Field K] [NormedField L] [IsAlgClosed L] [Algebra K L] (p : ℕ) [Fact p.Prime] {B : K[X]}
    (hB : ∀ x : L, ‖x‖ < 1 → Polynomial.aeval x B ≠ 0) :
    ∃ C Q : K[X], (∀ y : L, ‖y‖ < 1 → Polynomial.aeval y Q ≠ 0) ∧
      B * C = Polynomial.expand K p Q := by
  have hp_prime : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  have hp_pos : 0 < p := hp_prime.pos
  have hex (i j : Fin p) : ∃ P : K[X],
      PowerSeries.cartier K p i ((Polynomial.X ^ (j : ℕ) * B : K[X]) : K⟦X⟧) = (P : K⟦X⟧) := by
    obtain ⟨P, _, hP⟩ :=
      PowerSeries.exists_cartier_coe_polynomial_eq p i hp0 (Polynomial.X ^ (j : ℕ) * B)
    exact ⟨P, hP⟩
  choose M hM using hex
  have hcol (j : Fin p) : Polynomial.X ^ (j : ℕ) * B =
      ∑ i : Fin p, Polynomial.X ^ (i : ℕ) * Polynomial.expand K p (M i j) := by
    apply Polynomial.coe_inj.mp
    have hdec := PowerSeries.sum_X_pow_mul_expand_cartier p hp0
      ((Polynomial.X ^ (j : ℕ) * B : K[X]) : K⟦X⟧)
    rw [← Fin.sum_univ_eq_sum_range] at hdec; refine hdec.trans ?_
    change _ = Polynomial.coeToPowerSeries.ringHom
      (∑ i : Fin p, Polynomial.X ^ (i : ℕ) * Polynomial.expand K p (M i j))
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = ((Polynomial.X ^ (i : ℕ) * Polynomial.expand K p (M i j) : K[X]) : K⟦X⟧)
    rw [hM i j, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      powerSeries_expand_coe p hp0]
  let M_mat : Matrix (Fin p) (Fin p) K[X] := Matrix.of M
  let M_exp : Matrix (Fin p) (Fin p) K[X] := M_mat.map (Polynomial.expand K p)
  let Q : K[X] := M_mat.det
  have hdet_exp : M_exp.det = Polynomial.expand K p Q :=
    ((Polynomial.expand K p).toRingHom.map_det M_mat).symm
  let z0 : Fin p := ⟨0, hp_pos⟩
  let C : K[X] := ∑ j : Fin p, Polynomial.X ^ (j : ℕ) * M_exp.adjugate j z0
  have hBC : B * C = Polynomial.expand K p Q := calc
    B * ∑ j : Fin p, Polynomial.X ^ (j : ℕ) * M_exp.adjugate j z0
      = ∑ j : Fin p, (Polynomial.X ^ (j : ℕ) * B) * M_exp.adjugate j z0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin p, (∑ i : Fin p, Polynomial.X ^ (i : ℕ) * M_exp i j) * M_exp.adjugate j z0 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hcol j]; simp [M_exp, M_mat]
    _ = ∑ i : Fin p, Polynomial.X ^ (i : ℕ) * (M_exp * M_exp.adjugate) i z0 := by
          simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]; rfl
    _ = Polynomial.expand K p Q := by
          rw [Matrix.mul_adjugate, Finset.sum_eq_single z0 (fun i _ hi ↦ by simp [hi])
            (fun hz ↦ (hz (Finset.mem_univ z0)).elim)]; simp [z0, hdet_exp]
  refine ⟨C, Q, fun y hy hQy ↦ ?_, hBC⟩
  let My : Matrix (Fin p) (Fin p) L := M_mat.map (Polynomial.aeval y).toRingHom
  have hMy_det : My.det = 0 := by
    change ((Polynomial.aeval y).toRingHom.mapMatrix M_mat).det = 0
    rw [← RingHom.map_det]; exact hQy
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMy_det
  let φ : K →+* L := algebraMap K L
  let R : L[X] := ∑ j : Fin p, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hR_ne : R ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne; intro h0
    have hc : R.coeff j₀ = v j₀ := by
      simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Fin.val_ne_of_ne hj.symm])
        (fun h ↦ (h (Finset.mem_univ j₀)).elim)]; simp
    exact hj₀ (by simpa [h0] using hc.symm)
  have hR_deg : R.natDegree < p :=
    (Polynomial.natDegree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff hp_pos).mpr fun j _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (v j) j).trans_lt j.isLt
  have hexp_dvd (P : L[X]) : Polynomial.X ^ p - Polynomial.C y ∣
      Polynomial.expand L p P - Polynomial.C (P.eval y) := by
    induction P using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add, Polynomial.eval_add, Polynomial.C_add,
        show Polynomial.expand L p f + Polynomial.expand L p g - (Polynomial.C (f.eval y) +
          Polynomial.C (g.eval y)) = (Polynomial.expand L p f - Polynomial.C (f.eval y)) +
          (Polynomial.expand L p g - Polynomial.C (g.eval y)) by ring]
      exact dvd_add hf hg
    | monomial n a =>
      rw [Polynomial.expand_monomial, Polynomial.eval_monomial, Polynomial.C_mul,
        map_pow Polynomial.C y n, ← Polynomial.C_mul_X_pow_eq_monomial, mul_comm n p, pow_mul,
        ← mul_sub]
      exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (Polynomial.X ^ p) (Polynomial.C y) n) _
  have hdvd_BR : Polynomial.X ^ p - Polynomial.C y ∣ B.map φ * R := by
    have hBR : B.map φ * R = ∑ i : Fin p, Polynomial.X ^ (i : ℕ) *
        Polynomial.expand L p (∑ j : Fin p, Polynomial.C (v j) * (M i j).map φ) := calc
      B.map φ * ∑ j : Fin p, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
        = ∑ j : Fin p, Polynomial.C (v j) * (Polynomial.X ^ (j : ℕ) * B).map φ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
              rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]; ring
      _ = ∑ j : Fin p, Polynomial.C (v j) * ∑ i : Fin p,
            Polynomial.X ^ (i : ℕ) * Polynomial.expand L p ((M i j).map φ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hcol j, Polynomial.map_sum]; refine congrArg (Polynomial.C (v j) * ·)
              (Finset.sum_congr rfl fun i _ ↦ ?_)
            rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_expand]
      _ = ∑ i : Fin p, Polynomial.X ^ (i : ℕ) *
            Polynomial.expand L p (∑ j : Fin p, Polynomial.C (v j) * (M i j).map φ) := by
            simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, Polynomial.expand_C]; ring
    rw [hBR]; refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right ?_ _
    let Pi : L[X] := ∑ j : Fin p, Polynomial.C (v j) * (M i j).map φ
    have hPi0 : Pi.eval y = 0 := by
      have hmv : ∑ j : Fin p, Polynomial.aeval y (M i j) * v j = 0 := congrFun hv0 i
      change (Polynomial.evalRingHom y) Pi = 0; rw [map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hmv
      rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_map_algebraMap, mul_comm]
    have hd := hexp_dvd Pi; rwa [hPi0, map_zero, sub_zero] at hd
  have hcop_LB : IsCoprime (Polynomial.X ^ p - Polynomial.C y) (B.map φ) := by
    refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L
      (Polynomial.X ^ p - Polynomial.C y) (B.map φ)).mpr fun z ↦ ?_
    by_cases hz : Polynomial.aeval z (Polynomial.X ^ p - Polynomial.C y) = 0
    · right
      have hzp : z ^ p = y := by simpa [sub_eq_zero] using hz
      have hz_lt : ‖z‖ < 1 := by_contra fun hge ↦ hy.not_ge <| by
        rw [← hzp, norm_pow]; exact one_le_pow₀ (not_lt.mp hge)
      simpa [φ, Polynomial.aeval_map_algebraMap] using hB z hz_lt
    · exact Or.inl hz
  have hp_le := Polynomial.natDegree_le_of_dvd (hcop_LB.dvd_of_dvd_mul_left hdvd_BR) hR_ne
  rw [Polynomial.natDegree_X_pow_sub_C (n := p) y] at hp_le; omega

section Consequences

variable {K : Type u} {L : Type v}
  [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]

/-- Canonical $K$-algebra embedding $E_{0, K} \hookrightarrow K\llbracket X \rrbracket$ sending an
open-disc analytic element to its nonnegative-degree formal power series. -/
noncomputable def toPowerSeries (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) :
    DiscAnalyticElement K L →ₐ[K] K⟦X⟧ where
  toFun f := PowerSeries.mk fun m : ℕ ↦ (AnalyticElement.toAmice f.val).coeff m
  map_one' := by ext m; rcases m with _ | m <;> simp
  map_mul' f g := by
    obtain ⟨Ff, hFf⟩ := (AmiceRing.mem_range_ofBoundedPowerSeries_iff _).mpr
      ((mem_discAnalyticElement_iff hKL f.val).mp f.property)
    obtain ⟨Fg, hFg⟩ := (AmiceRing.mem_range_ofBoundedPowerSeries_iff _).mpr
      ((mem_discAnalyticElement_iff hKL g.val).mp g.property)
    ext m
    have hmul : AnalyticElement.toAmice (f * g).val = AmiceRing.ofBoundedPowerSeries (Ff * Fg) := by
      rw [Subalgebra.coe_mul, map_mul, ← hFf, ← hFg, map_mul]
    simp only [PowerSeries.coeff_mk, hmul, AmiceRing.coeff_ofBoundedPowerSeries_natCast,
      Subring.coe_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun ij _ ↦ by simp [← hFf, ← hFg]
  map_zero' := by ext m; simp
  map_add' f g := by ext m; simp
  commutes' c := by ext m; rcases m with _ | m <;> simp [PowerSeries.coeff_C]

@[simp] theorem coeff_toPowerSeries (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖)
    (f : DiscAnalyticElement K L) (m : ℕ) :
    (toPowerSeries hKL f).coeff m = (AnalyticElement.toAmice f.val).coeff m :=
  PowerSeries.coeff_mk m (fun m : ℕ ↦ (AnalyticElement.toAmice f.val).coeff m)

/-- `toPowerSeries` is injective. -/
theorem toPowerSeries_injective (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) :
    Function.Injective (toPowerSeries (K := K) (L := L) hKL) := fun f g h ↦ by
  apply Subtype.ext; apply AnalyticElement.ext; apply AmiceRing.ext; intro n
  by_cases hn : 0 ≤ n
  · simpa [Int.toNat_of_nonneg hn] using congrArg (PowerSeries.coeff n.toNat) h
  · simpa using ((mem_discAnalyticElement_iff hKL f.val).mp f.property n (not_le.mp hn)).trans
      ((mem_discAnalyticElement_iff hKL g.val).mp g.property n (not_le.mp hn)).symm

/-- An open-disc analytic element has Gauss norm at most `1` if and only if all of its formal
power series coefficients have norm at most `1`. -/
theorem norm_le_one_iff_forall_norm_coeff_toPowerSeries_le_one
    (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) (f : DiscAnalyticElement K L) :
    ‖f‖ ≤ 1 ↔ ∀ m : ℕ, ‖(toPowerSeries hKL f).coeff m‖ ≤ 1 := by
  change ‖f.val.val‖ ≤ 1 ↔ _; rw [AmiceRing.norm_le_iff]
  refine ⟨fun h m ↦ by simpa using h m, fun h n ↦ ?_⟩
  by_cases hn : 0 ≤ n
  · simpa [Int.toNat_of_nonneg hn] using h n.toNat
  · rw [show f.val.val.coeff n = 0 from
      (mem_discAnalyticElement_iff hKL f.val).mp f.property n (not_le.mp hn),
      norm_zero]; exact zero_le_one

/-- `DiscAnalyticElement K L` is stable under `AnalyticElement.deriv`. -/
theorem deriv_mem (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) {f : AnalyticElement K}
    (hf : f ∈ DiscAnalyticElement K L) : AnalyticElement.deriv f ∈ DiscAnalyticElement K L := by
  rw [mem_discAnalyticElement_iff hKL] at hf ⊢; intro n hn
  rw [AnalyticElement.toAmice_deriv, AmiceRing.coeff_deriv]
  by_cases hn1 : n + 1 = 0
  · rw [hn1, Int.cast_zero, zero_mul]
  · rw [hf (n + 1) (by omega), mul_zero]

/-- `DiscAnalyticElement K L` is stable under `AnalyticElement.eulerDeriv`. -/
theorem eulerDeriv_mem (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) {f : AnalyticElement K}
    (hf : f ∈ DiscAnalyticElement K L) :
    AnalyticElement.eulerDeriv f ∈ DiscAnalyticElement K L := by
  rw [mem_discAnalyticElement_iff hKL] at hf ⊢; intro n hn
  rw [AnalyticElement.toAmice_eulerDeriv, AmiceRing.coeff_eulerDeriv, hf n hn, mul_zero]

/-- `DiscAnalyticElement K L` is stable under `AnalyticElement.expand`. -/
theorem expand_mem (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) (m : ℕ) (hm : m ≠ 0)
    {f : AnalyticElement K} (hf : f ∈ DiscAnalyticElement K L) :
    AnalyticElement.expand m hm f ∈ DiscAnalyticElement K L := by
  rw [mem_discAnalyticElement_iff hKL] at hf ⊢; intro n hn
  rw [AnalyticElement.coeff_toAmice_expand]; split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    rw [Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hm), hf q (by_contra fun hge ↦
      hn.not_ge (mul_nonneg (Int.natCast_nonneg m) (not_lt.mp hge)))]
  · rfl

omit [CompleteSpace L] in
private lemma coe_mul_eq_of_ofRatFunc_div {A B : K[X]} (hB0 : B ≠ 0)
    {F : PowerSeries.HasGaussNorm.subring K 1}
    (hF : AmiceRing.ofBoundedPowerSeries F =
      AmiceRing.ofRatFunc (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)) :
    (B : K⟦X⟧) * F.val = (A : K⟦X⟧) := by
  have hm : AmiceRing.ofPolynomial B * AmiceRing.ofBoundedPowerSeries F =
      AmiceRing.ofPolynomial A := by rw [hF]; exact AmiceRing.ofRatFunc_div_mul_ofPolynomial A hB0
  ext m; have h1 := congrArg (fun x : AmiceRing K ↦ x.coeff m) hm
  rwa [AmiceRing.ofPolynomial_eq_ofBoundedPowerSeries B,
    AmiceRing.ofPolynomial_eq_ofBoundedPowerSeries A, ← map_mul,
    AmiceRing.coeff_ofBoundedPowerSeries_natCast, AmiceRing.coeff_ofBoundedPowerSeries_natCast]
    at h1

omit [CompleteSpace L] in
theorem amiceCartier_mem_closure_and_disc (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖)
    (p : ℕ) [Fact p.Prime] (f : DiscAnalyticElement K L) :
    amiceCartier p f.val.val ∈ closure (Set.range (AmiceRing.ofRatFunc (K := K))) ∧
      ∀ n : ℤ, n < 0 → (amiceCartier p f.val.val).coeff n = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  have hcont : Continuous (amiceCartier (K := K) p) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      have hsub : amiceCartier p a - amiceCartier p b = amiceCartier p (a - b) :=
        AmiceRing.ext fun n ↦ by dsimp [amiceCartier]; split_ifs <;> simp
      simpa [dist_eq_norm, hsub] using norm_amiceCartier_le p (a - b)).continuous
  have hrat : ∀ r ∈ RatFunc.isRegularOnOpenUnitDiscSubalgebra K L,
      ∃ s ∈ RatFunc.isRegularOnOpenUnitDiscSubalgebra K L,
        amiceCartier p (AmiceRing.ofRatFunc r) = AmiceRing.ofRatFunc s := by
    rintro r ⟨A, B, hB, rfl⟩
    obtain ⟨C, Q, hQ, hBC⟩ := exists_expand_multiple_openUnitDisc p hB
    have hQ0 : Q ≠ 0 := fun h0 ↦ hQ 0 (by simp) (by simp [h0])
    obtain ⟨P', _, hP'⟩ := PowerSeries.exists_cartier_coe_polynomial_eq p 0 hp0 (A * C)
    let s : RatFunc K := algebraMap K[X] (RatFunc K) P' / algebraMap K[X] (RatFunc K) Q
    have hs_mem : s ∈ RatFunc.isRegularOnOpenUnitDiscSubalgebra K L := ⟨P', Q, hQ, rfl⟩
    refine ⟨s, hs_mem, ?_⟩
    obtain ⟨Fr, hFr⟩ := (AmiceRing.mem_range_ofBoundedPowerSeries_iff _).mpr
      (fun _ hn ↦ coeff_ofRatFunc_eq_zero_of_mem_openUnitDisc hKL ⟨A, B, hB, rfl⟩ hn)
    obtain ⟨Fs, hFs⟩ := (AmiceRing.mem_range_ofBoundedPowerSeries_iff _).mpr
      (fun _ hn ↦ coeff_ofRatFunc_eq_zero_of_mem_openUnitDisc hKL hs_mem hn)
    have hBr := coe_mul_eq_of_ofRatFunc_div (fun h0 ↦ hB 0 (by simp) (by simp [h0])) hFr
    have hQexp_Fr : PowerSeries.expand p hp0 (Q : K⟦X⟧) * Fr.val = ((A * C : K[X]) : K⟦X⟧) := by
      rw [powerSeries_expand_coe p hp0, ← hBC]
      calc ((B * C : K[X]) : K⟦X⟧) * Fr.val
          = (C : K⟦X⟧) * ((B : K⟦X⟧) * Fr.val) := by push_cast; ring
        _ = ((A * C : K[X]) : K⟦X⟧) := by rw [hBr]; push_cast; ring
    have hcart_eq : (Q : K⟦X⟧) * PowerSeries.cartier K p 0 Fr.val = (Q : K⟦X⟧) * Fs.val := by
      rw [← PowerSeries.cartier_expand_mul p 0 hp0 hp_prime.pos (Q : K⟦X⟧) Fr.val, hQexp_Fr, hP',
        coe_mul_eq_of_ofRatFunc_div hQ0 hFs]
    have hps_eq : PowerSeries.cartier K p 0 Fr.val = Fs.val := mul_left_cancel₀
      (fun h0 ↦ hQ0 (Polynomial.coe_inj.mp (h0.trans Polynomial.coe_zero.symm))) hcart_eq
    apply AmiceRing.ext; intro n
    by_cases hn : 0 ≤ n
    · have hm := congrArg (PowerSeries.coeff n.toNat) hps_eq
      rw [PowerSeries.coeff_cartier, add_zero] at hm; dsimp [amiceCartier]
      rwa [ite_eq_left_iff.mpr fun h ↦ (h hn).elim, ← hFr, ← hFs,
        show (p : ℤ) * n = ((p * n.toNat : ℕ) : ℤ) by rw [Nat.cast_mul, Int.toNat_of_nonneg hn],
        AmiceRing.coeff_ofBoundedPowerSeries_natCast, AmiceRing.coeff_ofBoundedPowerSeries,
        ite_eq_left_iff.mpr fun h ↦ (h hn).elim]
    · dsimp [amiceCartier]; rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim,
        coeff_ofRatFunc_eq_zero_of_mem_openUnitDisc hKL hs_mem (not_le.mp hn)]
  let S0 : Set (AmiceRing K) := AmiceRing.ofRatFunc ''
    (RatFunc.isRegularOnOpenUnitDiscSubalgebra K L : Set (RatFunc K))
  have hf_clos : f.val.val ∈ closure S0 := by
    have hmem : (f.val : AnalyticElement K) ∈ ((RatFunc.isRegularOnOpenUnitDiscSubalgebra K L).map
        (AnalyticElement.ofRatFunc (K := K))).topologicalClosure := f.property
    rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Subalgebra.coe_map] at hmem
    exact closure_mono (by rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, rfl⟩)
      (image_closure_subset_closure_image AnalyticElement.isometry_toAmice.continuous
        ⟨f.val, hmem, rfl⟩)
  have hcart_clos : amiceCartier p f.val.val ∈ closure S0 := closure_mono
    (by rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩; obtain ⟨s, hs, heq⟩ := hrat r hr; exact ⟨s, hs, heq.symm⟩)
    (image_closure_subset_closure_image hcont ⟨_, hf_clos, rfl⟩)
  exact ⟨closure_mono (by rintro _ ⟨r, _, rfl⟩; exact ⟨r, rfl⟩) hcart_clos, fun n hn ↦ by
    dsimp [amiceCartier]; exact ite_eq_right_iff.mpr fun h ↦ (hn.not_ge h).elim⟩

/-- **Cartier stability of open-disc analytic elements**: for a prime `p`, the residue-zero Cartier
operator maps `DiscAnalyticElement K L` into itself. -/
noncomputable def cartier (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) (p : ℕ) [Fact p.Prime]
    (f : DiscAnalyticElement K L) : DiscAnalyticElement K L :=
  ⟨⟨amiceCartier p f.val.val, (amiceCartier_mem_closure_and_disc hKL p f).1⟩,
    (mem_discAnalyticElement_iff hKL _).mpr (amiceCartier_mem_closure_and_disc hKL p f).2⟩

/-- `toPowerSeries` intertwines `DiscAnalyticElement.cartier` with the residue-zero formal power
series Cartier operator `PowerSeries.cartier K p 0`. -/
@[simp] theorem toPowerSeries_cartier (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖)
    (p : ℕ) [Fact p.Prime] (f : DiscAnalyticElement K L) :
    toPowerSeries hKL (cartier hKL p f) = PowerSeries.cartier K p 0 (toPowerSeries hKL f) := by
  ext m; rw [coeff_toPowerSeries, PowerSeries.coeff_cartier, add_zero, coeff_toPowerSeries]
  change (if 0 ≤ (m : ℤ) then f.val.val.coeff ((p : ℤ) * (m : ℤ)) else 0) = _
  rw [ite_eq_left_iff.mpr fun h ↦ (h (Int.natCast_nonneg m)).elim, ← Nat.cast_mul]; rfl

/-- Uniqueness of `cartier hKL p f` via its formal power series expansion. -/
theorem eq_cartier_of_toPowerSeries_eq (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖)
    (p : ℕ) [Fact p.Prime] {f g : DiscAnalyticElement K L}
    (hg : toPowerSeries hKL g = PowerSeries.cartier K p 0 (toPowerSeries hKL f)) :
    g = cartier hKL p f :=
  toPowerSeries_injective hKL (hg.trans (toPowerSeries_cartier hKL p f).symm)

/-- The residue-zero Cartier operator on `DiscAnalyticElement K L` is contracting with respect to
the Gauss norm. -/
theorem norm_cartier_le (hKL : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖) (p : ℕ) [Fact p.Prime]
    (f : DiscAnalyticElement K L) : ‖cartier hKL p f‖ ≤ ‖f‖ :=
  norm_amiceCartier_le p f.val.val

end Consequences

end DiscAnalyticElement

end OpenDiscAndMittagLeffler

end LaurentSeries
