module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import TauCeti.RingTheory.PowerSeries.Bounded
public import PaperLib.FieldTheory.RatFunc.Derivative
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Int.LeastGreatest
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.PowerSeries.GaussNorm

/-!
# The Amice Ring of Bounded-Positive, Negatively Null Ultrametric Laurent Series

Over an ultrametric normed field $K$, the *Amice ring* $\mathcal{A}_K$ consists of formal two-sided
Laurent series $f = \sum_{n \in \mathbb{Z}} a_n Z^n$ whose coefficients are bounded in norm and tend
to zero as $n \to -\infty$. Equipped with the Gauss norm
$\lVert f \rVert = \sup_n \lVert a_n \rVert$ and Cauchy convolution (over complete $K$),
$\mathcal{A}_K$ is a complete ultrametric Banach $K$-algebra and an integral domain with
multiplicative Gauss norm, containing $K[X]$, $K(X)$, and bounded formal power series isometrically.

## Main declarations

* `LaurentSeries.AmiceRing`, `LaurentSeries.AmiceRing.monomial`, `LaurentSeries.AmiceRing.Z`,
  `LaurentSeries.AmiceRing.ZInv`: the Amice ring $\mathcal{A}_K$, Gauss norm (`norm_def`), and
  Banach algebra instances (`instNormedAddCommGroup`, `instIsUltrametricDist`, `instCompleteSpace`,
  `instNormedCommRing`, `instNormOneClass`, `instNormedAlgebra`).
* `LaurentSeries.AmiceRing.norm_mul`, `LaurentSeries.AmiceRing.instNormMulClass`,
  `LaurentSeries.AmiceRing.instIsDomain`: multiplicativity of the Gauss norm and domain structure.
* `LaurentSeries.AmiceRing.ofBoundedPowerSeries`,
  `LaurentSeries.AmiceRing.isUnit_iff_exists_norm_coeff_eq_norm`: bounded power series embedding and
  Christol's unit criterion.
* `LaurentSeries.AmiceRing.ofPolynomial`, `LaurentSeries.AmiceRing.ofRatFunc`,
  `LaurentSeries.AmiceRing.map`, `LaurentSeries.AmiceRing.deriv`,
  `LaurentSeries.AmiceRing.eulerDeriv`, `LaurentSeries.AmiceRing.deriv_eq_zero_iff`: embeddings,
  functoriality, and continuous $K$-derivations.
* `LaurentSeries.AmiceRing.ZInv_notMem_range_ofBoundedPowerSeries_padic`,
  `LaurentSeries.AmiceRing.isUnit_one_add_Z_padic`,
  `LaurentSeries.AmiceRing.exists_ne_zero_not_isUnit_padicComplex`: concrete $p$-adic witnesses.

## References

* Daniel Vargas-Montoya, *On the Algebraic Independence of $E$- and $G$-Functions, I: A $p$-adic
  Criterion*, arXiv:2502.00768 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

open Filter
open scoped Topology PowerSeries nonZeroDivisors Polynomial

namespace LaurentSeries

/-- The Amice ring $\mathcal{A}_K$ over an ultrametric normed field $K$, consisting of two-sided
formal Laurent series $\sum_{n \in \mathbb{Z}} a_n Z^n$ whose coefficients tend to $0$ as
$n \to -\infty$ and have bounded norms over $\mathbb{Z}$. -/
structure AmiceRing (K : Type u) [NormedField K] [IsUltrametricDist K] : Type u where
  /-- The $n$-th Laurent coefficient $a_n \in K$ ($n \in \mathbb{Z}$). -/
  coeff : ℤ → K
  /-- Coefficients in negative degrees tend to zero: $\lim_{n \to \infty} a_{-n} = 0$. -/
  tendsto_neg_coeff : Tendsto (fun n : ℕ ↦ coeff (-(n : ℤ))) atTop (𝓝 0)
  /-- All coefficient norms are uniformly bounded above on $\mathbb{Z}$. -/
  bddAbove_norm_coeff : BddAbove (Set.range fun n : ℤ ↦ ‖coeff n‖)

namespace AmiceRing

section AdditiveAndNorm

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

@[ext] theorem ext {f g : AmiceRing K} (h : ∀ n : ℤ, f.coeff n = g.coeff n) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

theorem coeff_inj {f g : AmiceRing K} : f.coeff = g.coeff ↔ f = g :=
  ⟨fun h ↦ ext (congrFun h), congrArg coeff⟩

private lemma norm_coeff_lt_of_le_neg {f : AmiceRing K} {ε : ℝ} {N : ℕ}
    (hN : ∀ m ≥ N, dist (f.coeff (-(m : ℤ))) 0 < ε) {k : ℤ} (hk : k ≤ -(N : ℤ)) :
    ‖f.coeff k‖ < ε := by
  have hm := hN (-k).toNat (by omega)
  rwa [show -((-k).toNat : ℤ) = k by omega, dist_zero_right] at hm

@[instance_reducible] instance instZero : Zero (AmiceRing K) :=
  ⟨⟨fun _ ↦ 0, tendsto_const_nhds, ⟨0, Set.forall_mem_range.mpr fun _ ↦ by simp⟩⟩⟩

@[instance_reducible] instance instAdd : Add (AmiceRing K) where
  add f g := ⟨fun n ↦ f.coeff n + g.coeff n,
    by simpa using f.tendsto_neg_coeff.add g.tendsto_neg_coeff, by
      obtain ⟨Bf, hBf⟩ := f.bddAbove_norm_coeff; obtain ⟨Bg, hBg⟩ := g.bddAbove_norm_coeff
      exact ⟨max Bf Bg, Set.forall_mem_range.mpr fun n ↦
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hBf ⟨n, rfl⟩) (hBg ⟨n, rfl⟩))⟩⟩

@[instance_reducible] instance instNeg : Neg (AmiceRing K) where
  neg f := ⟨fun n ↦ -f.coeff n, by simpa using f.tendsto_neg_coeff.neg,
    by simpa [norm_neg] using f.bddAbove_norm_coeff⟩

@[instance_reducible] instance instSub : Sub (AmiceRing K) where
  sub f g := ⟨fun n ↦ f.coeff n - g.coeff n,
    by simpa using f.tendsto_neg_coeff.sub g.tendsto_neg_coeff, by
      obtain ⟨Bf, hBf⟩ := f.bddAbove_norm_coeff; obtain ⟨Bg, hBg⟩ := g.bddAbove_norm_coeff
      exact ⟨max Bf Bg, Set.forall_mem_range.mpr fun n ↦ by
        rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le_max (hBf ⟨n, rfl⟩) (by simpa [norm_neg] using hBg ⟨n, rfl⟩))⟩⟩

@[instance_reducible] instance instSMul : SMul K (AmiceRing K) where
  smul c f := ⟨fun n ↦ c * f.coeff n, by simpa using f.tendsto_neg_coeff.const_mul c, by
    obtain ⟨Bf, hBf⟩ := f.bddAbove_norm_coeff
    exact ⟨‖c‖ * max Bf 0, Set.forall_mem_range.mpr fun n ↦ (norm_mul c _).le.trans
      (mul_le_mul_of_nonneg_left ((hBf ⟨n, rfl⟩).trans (le_max_left _ _)) (norm_nonneg c))⟩⟩

@[simp] theorem coeff_zero (n : ℤ) : (0 : AmiceRing K).coeff n = 0 := rfl

@[simp] theorem coeff_add (f g : AmiceRing K) (n : ℤ) : (f + g).coeff n = f.coeff n + g.coeff n :=
  rfl

@[simp] theorem coeff_neg (f : AmiceRing K) (n : ℤ) : (-f).coeff n = -f.coeff n := rfl

@[simp] theorem coeff_sub (f g : AmiceRing K) (n : ℤ) : (f - g).coeff n = f.coeff n - g.coeff n :=
  rfl

@[simp] theorem coeff_smul (c : K) (f : AmiceRing K) (n : ℤ) : (c • f).coeff n = c * f.coeff n :=
  rfl

@[instance_reducible] instance instAddCommGroup : AddCommGroup (AmiceRing K) :=
  { add_assoc := fun _ _ _ ↦ ext fun _ ↦ add_assoc _ _ _,
    zero_add := fun _ ↦ ext fun _ ↦ zero_add _, add_zero := fun _ ↦ ext fun _ ↦ add_zero _,
    nsmul := nsmulRec, zsmul := zsmulRec, neg_add_cancel := fun _ ↦ ext fun _ ↦ neg_add_cancel _,
    sub_eq_add_neg := fun _ _ ↦ ext fun _ ↦ sub_eq_add_neg _ _,
    add_comm := fun _ _ ↦ ext fun _ ↦ add_comm _ _ }

@[instance_reducible] instance instModule : Module K (AmiceRing K) :=
  { one_smul := fun _ ↦ ext fun _ ↦ one_mul _, mul_smul := fun _ _ _ ↦ ext fun _ ↦ mul_assoc _ _ _,
    smul_zero := fun _ ↦ ext fun _ ↦ mul_zero _, smul_add := fun _ _ _ ↦ ext fun _ ↦ mul_add _ _ _,
    add_smul := fun _ _ _ ↦ ext fun _ ↦ add_mul _ _ _,
    zero_smul := fun _ ↦ ext fun _ ↦ zero_mul _ }

/-- The single-term Laurent monomial $a Z^n \in \mathcal{A}_K$ ($n \in \mathbb{Z}$, $a \in K$). -/
def monomial (n : ℤ) (a : K) : AmiceRing K where
  coeff k := if k = n then a else 0
  tendsto_neg_coeff := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop (-n).toNat] with m _
    simp [show -(m : ℤ) ≠ n by omega]
  bddAbove_norm_coeff := ⟨‖a‖, Set.forall_mem_range.mpr fun _ ↦ by split_ifs <;> simp⟩

@[simp] theorem coeff_monomial (n k : ℤ) (a : K) :
    (monomial n a).coeff k = if k = n then a else 0 := rfl

theorem coeff_monomial_self (n : ℤ) (a : K) : (monomial n a).coeff n = a := by simp

theorem coeff_monomial_of_ne {n k : ℤ} (h : k ≠ n) (a : K) : (monomial n a).coeff k = 0 := by
  simp [h]

@[simp] theorem monomial_zero_right (n : ℤ) : monomial n (0 : K) = 0 := by ext; simp

theorem monomial_add (n : ℤ) (a b : K) : monomial n (a + b) = monomial n a + monomial n b := by
  ext k; by_cases h : k = n <;> simp [h]

theorem smul_monomial (c : K) (n : ℤ) (a : K) : c • monomial n a = monomial n (c * a) := by
  ext k; by_cases h : k = n <;> simp [h]

@[instance_reducible] instance instOne : One (AmiceRing K) := ⟨monomial 0 1⟩

@[simp] theorem coeff_one (n : ℤ) : (1 : AmiceRing K).coeff n = if n = 0 then 1 else 0 := rfl

instance instNontrivial : Nontrivial (AmiceRing K) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (α := K) (by simpa using congrArg (fun f ↦ f.coeff 0) h)⟩⟩

/-- The Laurent indeterminate $Z = 1 \cdot Z^1 \in \mathcal{A}_K$. -/
def Z : AmiceRing K := monomial 1 1

/-- The inverse Laurent indeterminate $Z^{-1} = 1 \cdot Z^{-1} \in \mathcal{A}_K$. -/
def ZInv : AmiceRing K := monomial (-1) 1

@[simp] theorem coeff_Z (n : ℤ) : (Z : AmiceRing K).coeff n = if n = 1 then 1 else 0 := rfl

@[simp] theorem coeff_ZInv (n : ℤ) : (ZInv : AmiceRing K).coeff n = if n = -1 then 1 else 0 := rfl

/-- Normed additive commutative group structure on `AmiceRing K` via the Gauss norm
$\lVert f \rVert = \sup_{n \in \mathbb{Z}} \lVert f_n \rVert$. -/
@[instance_reducible]
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (AmiceRing K) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ ⨆ n : ℤ, ‖f.coeff n‖, map_zero' := by simp, neg' := fun _ ↦ by simp,
      add_le' := fun f g ↦ (ciSup_le fun n ↦ (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (le_ciSup f.bddAbove_norm_coeff n) (le_ciSup g.bddAbove_norm_coeff n))).trans
        (max_le_add_of_nonneg ((norm_nonneg _).trans (le_ciSup f.bddAbove_norm_coeff 0))
          ((norm_nonneg _).trans (le_ciSup g.bddAbove_norm_coeff 0))),
      eq_zero_of_map_eq_zero' := fun f h ↦ ext fun n ↦ norm_eq_zero.mp <|
        le_antisymm ((le_ciSup f.bddAbove_norm_coeff n).trans h.le) (norm_nonneg _) }

theorem norm_def (f : AmiceRing K) : ‖f‖ = ⨆ n : ℤ, ‖f.coeff n‖ := rfl

theorem norm_coeff_le_norm (f : AmiceRing K) (n : ℤ) : ‖f.coeff n‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove_norm_coeff n

/-- The Gauss norm of $f$ is at most $r$ if and only if every coefficient norm is at most $r$. -/
theorem norm_le_iff {f : AmiceRing K} {r : ℝ} : ‖f‖ ≤ r ↔ ∀ n : ℤ, ‖f.coeff n‖ ≤ r :=
  ⟨fun h n ↦ (norm_coeff_le_norm f n).trans h, ciSup_le⟩

theorem norm_add_le_max (f g : AmiceRing K) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  norm_le_iff.mpr fun n ↦ (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (norm_coeff_le_norm f n) (norm_coeff_le_norm g n))

instance instIsUltrametricDist : IsUltrametricDist (AmiceRing K) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm norm_add_le_max

@[instance_reducible] instance instNormedSpace : NormedSpace K (AmiceRing K) where
  norm_smul_le c f := norm_le_iff.mpr fun n ↦ (norm_mul c _).le.trans
    (mul_le_mul_of_nonneg_left (norm_coeff_le_norm f n) (norm_nonneg c))

@[simp] theorem norm_monomial (n : ℤ) (a : K) : ‖monomial n a‖ = ‖a‖ :=
  le_antisymm (norm_le_iff.mpr fun k ↦ by by_cases h : k = n <;> simp [h])
    (by simpa using norm_coeff_le_norm (monomial n a) n)

@[simp] theorem norm_Z : ‖(Z : AmiceRing K)‖ = 1 := by simp [Z]

@[simp] theorem norm_ZInv : ‖(ZInv : AmiceRing K)‖ = 1 := by simp [ZInv]

theorem uniformContinuous_coeff (n : ℤ) : UniformContinuous fun f : AmiceRing K ↦ f.coeff n :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
    simpa [dist_eq_norm] using norm_coeff_le_norm (f - g) n).uniformContinuous

@[continuity, fun_prop]
theorem continuous_coeff (n : ℤ) : Continuous fun f : AmiceRing K ↦ f.coeff n :=
  (uniformContinuous_coeff n).continuous

/-- Over a complete ultrametric field `K`, `AmiceRing K` is complete for the Gauss norm. -/
instance instCompleteSpace [CompleteSpace K] : CompleteSpace (AmiceRing K) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  choose a ha using fun n ↦
    cauchySeq_tendsto_of_complete ((uniformContinuous_coeff n).comp_cauchySeq hF)
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ n : ℤ, ‖(F k).coeff n - a n‖ ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF ε hε
    refine ⟨N, fun k hk n ↦ le_of_tendsto ((tendsto_const_nhds.sub (ha n)).norm) ?_⟩
    filter_upwards [eventually_ge_atTop N] with l hl
    exact (norm_coeff_le_norm (F k - F l) n).trans
      ((dist_eq_norm (F k) (F l)).symm ▸ (hN k hk l hl).le)
  have hneg : Tendsto (fun m : ℕ ↦ a (-(m : ℤ))) atTop (𝓝 0) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (F N).tendsto_neg_coeff (ε / 2) (half_pos hε)
      refine ⟨M, fun m hm ↦ ?_⟩
      rw [dist_zero_right, show a (-(m : ℤ)) =
        (F N).coeff (-(m : ℤ)) + (a (-(m : ℤ)) - (F N).coeff (-(m : ℤ))) by abel]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
        (lt_trans (by simpa [dist_zero_right] using hM m hm) (half_lt_self hε))
        (by rw [norm_sub_rev]; exact (hN N le_rfl (-(m : ℤ))).trans_lt (half_lt_self hε)))
  have hbdd : BddAbove (Set.range fun n : ℤ ↦ ‖a n‖) := by
    obtain ⟨N, hN⟩ := hunif 1 one_pos
    refine ⟨max ‖F N‖ 1, Set.forall_mem_range.mpr fun n ↦ ?_⟩
    rw [show a n = (F N).coeff n + (a n - (F N).coeff n) by abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_coeff_le_norm _ _)
      (by rw [norm_sub_rev]; exact hN N le_rfl n))
  refine ⟨⟨a, hneg, hbdd⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  exact ⟨N, fun k hk ↦ by
    rw [dist_eq_norm]; exact (norm_le_iff.mpr fun n ↦ hN k hk n).trans_lt (half_lt_self hε)⟩

end AdditiveAndNorm

section ConvolutionAndGaussMultiplicativity

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma tendsto_cofinite_mul_coeff (f g : AmiceRing K) (n : ℤ) :
    Tendsto (fun k : ℤ ↦ f.coeff k * g.coeff (n - k)) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := max (max ‖f‖ ‖g‖) 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp f.tendsto_neg_coeff (ε / M) (div_pos hε hM)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp g.tendsto_neg_coeff (ε / M) (div_pos hε hM)
  rw [eventually_cofinite]
  refine (Set.finite_Ioo (-(N₁ : ℤ)) (n + (N₂ : ℤ))).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, norm_mul, not_lt] at hk
  refine ⟨by_contra fun hle ↦ hk.not_gt ?_, by_contra fun hge ↦ hk.not_gt ?_⟩
  · exact (mul_le_mul_of_nonneg_left ((norm_coeff_le_norm g _).trans
      ((le_max_right _ _).trans (le_max_left _ _))) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right (norm_coeff_lt_of_le_neg hN₁ (not_lt.mp hle)) hM).trans_eq
        (div_mul_cancel₀ ε hM.ne'))
  · exact (mul_le_mul_of_nonneg_right ((norm_coeff_le_norm f k).trans
      ((le_max_left _ _).trans (le_max_left _ _))) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left (norm_coeff_lt_of_le_neg hN₂
        (by have := not_lt.mp hge; omega)) hM).trans_eq (mul_div_cancel₀ ε hM.ne'))

/-- For `f, g : AmiceRing K` and `n : ℤ`, the Cauchy convolution family
`k ↦ f.coeff k * g.coeff (n - k)` is unconditionally summable in `K`. -/
theorem summable_coeff_mul_coeff (f g : AmiceRing K) (n : ℤ) :
    Summable fun k : ℤ ↦ f.coeff k * g.coeff (n - k) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_cofinite_mul_coeff f g n)

omit [CompleteSpace K] in
@[instance_reducible] noncomputable instance instMul : Mul (AmiceRing K) where
  mul f g :=
    { coeff := fun n ↦ ∑' k : ℤ, f.coeff k * g.coeff (n - k)
      tendsto_neg_coeff := Metric.tendsto_atTop.mpr fun ε hε ↦ by
        let M : ℝ := max (max ‖f‖ ‖g‖) 1
        have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
        have hδ : 0 < ε / (2 * M) := div_pos hε (by positivity)
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp f.tendsto_neg_coeff (ε / (2 * M)) hδ
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp g.tendsto_neg_coeff (ε / (2 * M)) hδ
        refine ⟨N₁ + N₂, fun m hm ↦ ?_⟩; rw [dist_zero_right]
        refine lt_of_le_of_lt
          (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le fun k ↦ ?_)
          (half_lt_self hε)
        rw [norm_mul]
        have hfkM : ‖f.coeff k‖ ≤ M :=
          (norm_coeff_le_norm f k).trans ((le_max_left ‖f‖ ‖g‖).trans (le_max_left _ 1))
        have hgkM : ‖g.coeff (-(m : ℤ) - k)‖ ≤ M :=
          (norm_coeff_le_norm g _).trans ((le_max_right ‖f‖ ‖g‖).trans (le_max_left _ 1))
        by_cases hk : k ≤ -(N₁ : ℤ)
        · exact (mul_le_mul (norm_coeff_lt_of_le_neg hN₁ hk).le hgkM (norm_nonneg _) hδ.le).trans_eq
            (by field_simp)
        · exact (mul_le_mul hfkM (norm_coeff_lt_of_le_neg hN₂ (by omega)).le
            (norm_nonneg _) hM.le).trans_eq (by field_simp)
      bddAbove_norm_coeff := ⟨‖f‖ * ‖g‖, Set.forall_mem_range.mpr fun n ↦
        IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg (norm_nonneg f)
          (norm_nonneg g)) fun k ↦ by
          rw [norm_mul]; exact mul_le_mul (norm_coeff_le_norm f k) (norm_coeff_le_norm g (n - k))
            (norm_nonneg _) (norm_nonneg f)⟩ }

omit [CompleteSpace K] in
theorem coeff_mul (f g : AmiceRing K) (n : ℤ) :
    (f * g).coeff n = ∑' k : ℤ, f.coeff k * g.coeff (n - k) := rfl

private lemma summable_triple_coeff (f g h : AmiceRing K) (n : ℤ) :
    Summable fun p : ℤ × ℤ ↦ f.coeff p.1 * g.coeff p.2 * h.coeff (n - p.1 - p.2) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := max (max ‖f‖ ‖g‖) (max ‖h‖ 1)
  have hM : 0 < M := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hM2 : 0 < M * M := mul_pos hM hM
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp f.tendsto_neg_coeff (ε / (M * M)) (div_pos hε hM2)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp g.tendsto_neg_coeff (ε / (M * M)) (div_pos hε hM2)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp h.tendsto_neg_coeff (ε / (M * M)) (div_pos hε hM2)
  let B : ℤ := max (max (N₁ : ℤ) (N₂ : ℤ)) (N₃ : ℤ)
  rw [eventually_cofinite]
  refine ((Set.finite_Icc (-B) (n + 2 * B)).prod (Set.finite_Icc (-B) (n + 2 * B))).subset
    fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, norm_mul, not_lt] at hp
  have hlt_prod {a b c : ℝ} (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (ha : a < ε / (M * M))
      (hb : b ≤ M) (hc : c ≤ M) : a * (b * c) < ε :=
    (mul_le_mul_of_nonneg_left (mul_le_mul hb hc hc0 hM.le) ha0).trans_lt
      ((mul_lt_mul_of_pos_right ha hM2).trans_eq (div_mul_cancel₀ ε hM2.ne'))
  have hfp : ‖f.coeff p.1‖ ≤ M :=
    (norm_coeff_le_norm f p.1).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hgp : ‖g.coeff p.2‖ ≤ M :=
    (norm_coeff_le_norm g p.2).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hhp : ‖h.coeff (n - p.1 - p.2)‖ ≤ M :=
    (norm_coeff_le_norm h _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hi : -(N₁ : ℤ) < p.1 := by_contra fun hle ↦ hp.not_gt <| by
    rw [mul_assoc]
    exact hlt_prod (norm_nonneg _) (norm_nonneg _) (norm_coeff_lt_of_le_neg hN₁ (not_lt.mp hle))
      hgp hhp
  have hj : -(N₂ : ℤ) < p.2 := by_contra fun hle ↦ hp.not_gt <| by
    rw [show ‖f.coeff p.1‖ * ‖g.coeff p.2‖ * ‖h.coeff (n - p.1 - p.2)‖ =
      ‖g.coeff p.2‖ * (‖f.coeff p.1‖ * ‖h.coeff (n - p.1 - p.2)‖) by ring]
    exact hlt_prod (norm_nonneg _) (norm_nonneg _) (norm_coeff_lt_of_le_neg hN₂ (not_lt.mp hle))
      hfp hhp
  have hk : -(N₃ : ℤ) < n - p.1 - p.2 := by_contra fun hle ↦ hp.not_gt <| by
    rw [mul_comm]
    exact hlt_prod (norm_nonneg _) (norm_nonneg _) (norm_coeff_lt_of_le_neg hN₃ (not_lt.mp hle))
      hfp hgp
  have hB1 : (N₁ : ℤ) ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB2 : (N₂ : ℤ) ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB3 : (N₃ : ℤ) ≤ B := le_max_right _ _
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

@[instance_reducible] noncomputable instance instCommRing : CommRing (AmiceRing K) where
  __ := instAddCommGroup
  __ := instMul
  __ := instOne
  zero_mul _ := ext fun _ ↦ by simp [coeff_mul]
  mul_zero _ := ext fun _ ↦ by simp [coeff_mul]
  one_mul g := ext fun n ↦ by
    rw [coeff_mul, tsum_eq_single 0 (fun k hk ↦ by simp [hk])]; simp
  mul_one f := ext fun n ↦ by
    rw [coeff_mul, tsum_eq_single n (fun k hk ↦ by simp [sub_ne_zero.mpr hk.symm])]; simp
  left_distrib f g h := ext fun n ↦ by
    simp only [coeff_mul, coeff_add, mul_add]
    exact (summable_coeff_mul_coeff f g n).tsum_add (summable_coeff_mul_coeff f h n)
  right_distrib f g h := ext fun n ↦ by
    simp only [coeff_mul, coeff_add, add_mul]
    exact (summable_coeff_mul_coeff f h n).tsum_add (summable_coeff_mul_coeff g h n)
  mul_comm f g := ext fun n ↦ by
    rw [coeff_mul, coeff_mul, ← (Equiv.subLeft n).tsum_eq]
    exact tsum_congr fun _ ↦ by simp [Equiv.subLeft_apply, mul_comm]
  mul_assoc f g h := ext fun n ↦ by
    simp only [coeff_mul]; simp_rw [← tsum_mul_right, ← tsum_mul_left, mul_assoc]
    have hS : Summable fun p : ℤ × ℤ ↦ f.coeff p.1 * (g.coeff p.2 * h.coeff (n - p.1 - p.2)) :=
      (summable_triple_coeff f g h n).congr fun _ ↦ mul_assoc _ _ _
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p ↦ (p.2, p.1 - p.2), invFun := fun q ↦ (q.1 + q.2, q.1),
        left_inv := fun p ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp }
    have hS' : Summable fun p : ℤ × ℤ ↦ f.coeff p.2 * (g.coeff (p.1 - p.2) * h.coeff (n - p.1)) :=
      (e.summable_iff.mpr hS).congr fun p ↦ by
        simp only [Function.comp_apply, Equiv.coe_fn_mk, e]; congr 3; omega
    rw [(hS'.hasSum.prod_fiberwise fun k ↦ by
        simpa only [mul_assoc] using
          ((summable_coeff_mul_coeff f g k).mul_right (h.coeff (n - k))).hasSum).tsum_eq,
      (hS.hasSum.prod_fiberwise fun i ↦
        ((summable_coeff_mul_coeff g h (n - i)).mul_left (f.coeff i)).hasSum).tsum_eq,
      ← e.symm.tsum_eq]
    exact tsum_congr fun p ↦ by simp only [Equiv.coe_fn_symm_mk, e]; congr 3 <;> omega

omit [CompleteSpace K] in
theorem monomial_mul_monomial (m n : ℤ) (a b : K) :
    monomial m a * monomial n b = monomial (m + n) (a * b) := by
  ext k; rw [coeff_mul, tsum_eq_single m (fun j hj ↦ by simp [hj])]
  by_cases hk : k = m + n
  · subst hk; simp
  · simp [hk, show k - m ≠ n by omega]

omit [CompleteSpace K] in
@[simp] theorem Z_mul_ZInv : (Z : AmiceRing K) * ZInv = 1 := by
  rw [Z, ZInv, monomial_mul_monomial]; norm_num; rfl

@[simp] theorem ZInv_mul_Z : (ZInv : AmiceRing K) * Z = 1 := by rw [mul_comm, Z_mul_ZInv]

theorem isUnit_Z : IsUnit (Z : AmiceRing K) := ⟨⟨Z, ZInv, Z_mul_ZInv, ZInv_mul_Z⟩, rfl⟩

theorem isUnit_ZInv : IsUnit (ZInv : AmiceRing K) := ⟨⟨ZInv, Z, ZInv_mul_Z, Z_mul_ZInv⟩, rfl⟩

@[simp] theorem Z_pow (m : ℕ) : (Z : AmiceRing K) ^ m = monomial (m : ℤ) 1 := by
  induction m with
  | zero => simp; rfl
  | succ m ih => rw [pow_succ, ih, Z, monomial_mul_monomial, mul_one, Nat.cast_add, Nat.cast_one]

@[simp] theorem ZInv_pow (m : ℕ) : (ZInv : AmiceRing K) ^ m = monomial (-(m : ℤ)) 1 := by
  induction m with
  | zero => simp; rfl
  | succ m ih => rw [pow_succ, ih, ZInv, monomial_mul_monomial, mul_one]; congr 1; omega

omit [CompleteSpace K] in
@[simp] theorem coeff_Z_mul (f : AmiceRing K) (n : ℤ) : (Z * f).coeff n = f.coeff (n - 1) := by
  rw [coeff_mul, tsum_eq_single 1 (fun k hk ↦ by simp [Z, hk])]; simp [Z]

omit [CompleteSpace K] in
@[simp] theorem coeff_ZInv_mul (f : AmiceRing K) (n : ℤ) :
    (ZInv * f).coeff n = f.coeff (n + 1) := by
  rw [coeff_mul, tsum_eq_single (-1) (fun k hk ↦ by simp [ZInv, hk])]; simp [ZInv, sub_neg_eq_add]

@[instance_reducible] noncomputable instance instNormedCommRing : NormedCommRing (AmiceRing K) where
  __ := instCommRing
  __ := instNormedAddCommGroup
  norm_mul_le f g := norm_le_iff.mpr fun n ↦
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg (norm_nonneg f)
      (norm_nonneg g)) fun k ↦ by
      rw [norm_mul]; exact mul_le_mul (norm_coeff_le_norm f k) (norm_coeff_le_norm g (n - k))
        (norm_nonneg _) (norm_nonneg f)

instance instNormOneClass : NormOneClass (AmiceRing K) :=
  ⟨(norm_monomial 0 (1 : K)).trans norm_one⟩

@[instance_reducible] noncomputable instance instAlgebra : Algebra K (AmiceRing K) where
  __ := instModule
  algebraMap :=
    { toFun := fun c ↦ monomial 0 c, map_one' := rfl, map_zero' := monomial_zero_right 0,
      map_mul' := fun a b ↦ by rw [monomial_mul_monomial, zero_add],
      map_add' := monomial_add 0 }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := ext fun n ↦ by
    change (c • f).coeff n = (monomial 0 c * f).coeff n
    rw [coeff_smul, coeff_mul, tsum_eq_single 0 (fun k hk ↦ by simp [hk])]; simp

@[instance_reducible]
noncomputable instance instNormedAlgebra : NormedAlgebra K (AmiceRing K) :=
  { instAlgebra with norm_smul_le := norm_smul_le }

theorem algebraMap_def (c : K) : algebraMap K (AmiceRing K) c = monomial 0 c := rfl

@[simp] theorem coeff_algebraMap (c : K) (n : ℤ) :
    (algebraMap K (AmiceRing K) c).coeff n = if n = 0 then c else 0 := rfl

omit [CompleteSpace K] in
private lemma gaussNorm_one_mul_of_hasGaussNorm {F G : K⟦X⟧}
    (hF : F.HasGaussNorm norm 1) (hG : G.HasGaussNorm norm 1) :
    (F * G).gaussNorm norm 1 = F.gaussNorm norm 1 * G.gaussNorm norm 1 := by
  have hFG := TauCeti.PowerSeries.hasGaussNorm_mul zero_le_one hF hG
  refine le_antisymm (TauCeti.PowerSeries.gaussNorm_mul_le zero_le_one hF hG) ?_
  have key (i j : ℕ) : ‖F.coeff i‖ * ‖G.coeff j‖ ≤ (F * G).gaussNorm norm 1 := by
    let r : ℕ → ℝ := fun k ↦ 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)
    have hr0 (k : ℕ) : 0 < r k := by
      have : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < k + 1 + 1))
      dsimp [r]; linarith
    have hr1 (k : ℕ) : r k < 1 := by
      have : 0 < (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by positivity
      dsimp [r]; linarith
    have h0 : Tendsto r atTop (𝓝 1) := by
      simpa [r, Function.comp_def, one_div] using tendsto_const_nhds.sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
    refine le_of_tendsto (by simpa using (h0.pow (i + j)).const_mul (‖F.coeff i‖ * ‖G.coeff j‖))
      (Eventually.of_forall fun k ↦ ?_)
    have hFr := hF.isRestricted_of_abs_lt (by rw [abs_of_pos (hr0 k)]; exact hr1 k)
    have hGr := hG.isRestricted_of_abs_lt (by rw [abs_of_pos (hr0 k)]; exact hr1 k)
    calc ‖F.coeff i‖ * ‖G.coeff j‖ * (r k) ^ (i + j)
        = (‖F.coeff i‖ * (r k) ^ i) * (‖G.coeff j‖ * (r k) ^ j) := by rw [pow_add]; ring
      _ ≤ F.gaussNorm norm (r k) * G.gaussNorm norm (r k) :=
          mul_le_mul (PowerSeries.le_gaussNorm norm (r k) F
              (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hFr) i)
            (PowerSeries.le_gaussNorm norm (r k) G
              (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hGr) j)
            (mul_nonneg (norm_nonneg _) (pow_nonneg (hr0 k).le _))
            (PowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg)
      _ = (F * G).gaussNorm norm (r k) :=
          (TauCeti.PowerSeries.gaussNorm_mul_of_isRestricted (hr0 k) hFr hGr).symm
      _ ≤ (F * G).gaussNorm norm 1 :=
          TauCeti.PowerSeries.gaussNorm_le_gaussNorm_of_le norm_nonneg (hr0 k).le (hr1 k).le hFG
  have h1 (i : ℕ) : ‖F.coeff i‖ * G.gaussNorm norm 1 ≤ (F * G).gaussNorm norm 1 := by
    by_cases hFi : F.coeff i = 0; · simp [hFi, PowerSeries.gaussNorm_nonneg norm 1 _ norm_nonneg]
    have hFi_pos := norm_pos_iff.mpr hFi
    rw [← le_div_iff₀' hFi_pos, PowerSeries.gaussNorm_eq]
    exact ciSup_le fun j ↦ (le_div_iff₀' hFi_pos).mpr (by simpa using key i j)
  by_cases hG0 : G.gaussNorm norm 1 = 0
  · simp [hG0, PowerSeries.gaussNorm_nonneg norm 1 _ norm_nonneg]
  have hG_pos := (PowerSeries.gaussNorm_nonneg norm 1 G norm_nonneg).lt_of_ne' hG0
  rw [← le_div_iff₀ hG_pos, PowerSeries.gaussNorm_eq]
  exact ciSup_le fun i ↦ (le_div_iff₀ hG_pos).mpr (by simpa using h1 i)

/-- Isometric ring embedding of bounded formal power series
`PowerSeries.HasGaussNorm.subring K 1` into `AmiceRing K`. -/
noncomputable def ofBoundedPowerSeries : PowerSeries.HasGaussNorm.subring K 1 →+* AmiceRing K where
  toFun F :=
    { coeff := fun n ↦ if 0 ≤ n then (F : K⟦X⟧).coeff n.toNat else 0
      tendsto_neg_coeff := tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_gt_atTop 0] with m hm
        rw [ite_eq_right_iff.mpr fun h ↦ (by omega : False).elim]
      bddAbove_norm_coeff := by
        obtain ⟨B, hB⟩ := PowerSeries.HasGaussNorm.mem_subring_one_iff.mp F.property
        exact ⟨max B 0, Set.forall_mem_range.mpr fun n ↦ by
          split_ifs; · exact (hB ⟨n.toNat, rfl⟩).trans (le_max_left _ _)
          · simp⟩ }
  map_one' := ext fun n ↦ by
    dsimp only; rw [Subring.coe_one, coeff_one]
    by_cases hn : 0 ≤ n
    · by_cases h0 : n = 0
      · subst h0; simp
      · simp [hn, h0, PowerSeries.coeff_one, show n.toNat ≠ 0 by omega]
    · simp [hn, show n ≠ 0 by omega]
  map_zero' := ext fun _ ↦ by dsimp only; simp
  map_add' _ _ := ext fun n ↦ by
    dsimp only; rw [Subring.coe_add, coeff_add]; by_cases hn : 0 ≤ n <;> simp [hn]
  map_mul' F G := ext fun n ↦ by
    dsimp only; rw [Subring.coe_mul, coeff_mul]
    by_cases hn : 0 ≤ n
    · simp only [hn, ↓reduceIte, PowerSeries.coeff_mul]
      rw [tsum_eq_sum (s := Finset.Icc 0 n), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      · refine Finset.sum_bij (fun m _ ↦ (m : ℤ))
          (fun m hm ↦ Finset.mem_Icc.mpr ⟨Int.natCast_nonneg m,
            by have := Finset.mem_range.mp hm; omega⟩) (fun _ _ _ _ ↦ Int.ofNat.inj)
          (fun k hk ↦ ⟨k.toNat, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
            Int.toNat_of_nonneg (Finset.mem_Icc.mp hk).1⟩) fun m hm ↦ ?_
        have := Finset.mem_range.mp hm
        rw [ite_eq_left_iff.mpr fun h ↦ (h (Int.natCast_nonneg m)).elim,
          ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, Int.toNat_natCast,
          show (n - (m : ℤ)).toNat = n.toNat - m by omega]
      · intro k hk; rcases not_and_or.mp (Finset.mem_Icc.not.mp hk) with hk1 | hk2
        · rw [ite_eq_right_iff.mpr fun h ↦ (hk1 h).elim, zero_mul]
        · rw [mul_comm, ite_eq_right_iff.mpr fun h ↦ (hk2 (by omega)).elim, zero_mul]
    · simp only [hn, ↓reduceIte]; refine ((tsum_congr fun k ↦ ?_).trans tsum_zero).symm
      by_cases hk : 0 ≤ k
      · rw [mul_comm, ite_eq_right_iff.mpr fun h ↦ (hn (by omega)).elim, zero_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, zero_mul]

@[simp] theorem coeff_ofBoundedPowerSeries (F : PowerSeries.HasGaussNorm.subring K 1) (n : ℤ) :
    (ofBoundedPowerSeries F).coeff n = if 0 ≤ n then (F : K⟦X⟧).coeff n.toNat else 0 := rfl

theorem coeff_ofBoundedPowerSeries_natCast (F : PowerSeries.HasGaussNorm.subring K 1)
    (m : ℕ) : (ofBoundedPowerSeries F).coeff m = (F : K⟦X⟧).coeff m := by simp

theorem coeff_ofBoundedPowerSeries_of_neg (F : PowerSeries.HasGaussNorm.subring K 1)
    {n : ℤ} (hn : n < 0) : (ofBoundedPowerSeries F).coeff n = 0 := by
  rw [coeff_ofBoundedPowerSeries, ite_eq_right_iff.mpr fun h ↦ (hn.not_ge h).elim]

@[simp] theorem norm_ofBoundedPowerSeries (F : PowerSeries.HasGaussNorm.subring K 1) :
    ‖ofBoundedPowerSeries F‖ = ‖F‖ :=
  le_antisymm (norm_le_iff.mpr fun n ↦ by
      rw [coeff_ofBoundedPowerSeries]; split_ifs
      · simpa using TauCeti.PowerSeries.HasGaussNorm.norm_coeff_mul_pow_le F n.toNat
      · simp)
    (TauCeti.PowerSeries.HasGaussNorm.norm_le_iff.mpr fun m ↦ by
      simpa using norm_coeff_le_norm (ofBoundedPowerSeries F) m)

theorem isometry_ofBoundedPowerSeries : Isometry (ofBoundedPowerSeries (K := K)) :=
  Isometry.of_dist_eq fun _ _ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_ofBoundedPowerSeries]

theorem ofBoundedPowerSeries_injective : Function.Injective (ofBoundedPowerSeries (K := K)) :=
  isometry_ofBoundedPowerSeries.injective

/-- An element of `AmiceRing K` lies in the range of `ofBoundedPowerSeries` if and only if all of
its negative-degree Laurent coefficients vanish. -/
theorem mem_range_ofBoundedPowerSeries_iff (f : AmiceRing K) :
    f ∈ (ofBoundedPowerSeries (K := K)).range ↔ ∀ n : ℤ, n < 0 → f.coeff n = 0 := by
  refine ⟨fun ⟨F, hF⟩ n hn ↦ hF ▸ coeff_ofBoundedPowerSeries_of_neg F hn, fun hf ↦ ?_⟩
  refine ⟨⟨PowerSeries.mk fun m : ℕ ↦ f.coeff m, PowerSeries.HasGaussNorm.mem_subring_one_iff.mpr
    ⟨‖f‖, Set.forall_mem_range.mpr fun m ↦ by simpa using norm_coeff_le_norm f m⟩⟩, ext fun n ↦ ?_⟩
  rw [coeff_ofBoundedPowerSeries]; split_ifs with hn
  · simp [Int.toNat_of_nonneg hn]
  · exact (hf n (not_le.mp hn)).symm

/-- **Multiplicativity of the Gauss norm** on `AmiceRing K`. -/
protected theorem norm_mul (f g : AmiceRing K) : ‖f * g‖ = ‖f‖ * ‖g‖ := by
  refine le_antisymm (norm_mul_le f g) ?_
  have key (i j : ℤ) : ‖f.coeff i‖ * ‖g.coeff j‖ ≤ ‖f * g‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let M : ℝ := max (max ‖f‖ ‖g‖) 1
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hδ : 0 < ε / M := div_pos hε hM
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp f.tendsto_neg_coeff (ε / M) hδ
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp g.tendsto_neg_coeff (ε / M) hδ
    let N : ℕ := max (max N₁ N₂) (max (-i).toNat (-j).toNat) + 1
    have hNN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_succ _)
    have hNN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_succ _)
    have hNi : (-i).toNat ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)
    have hNj : (-j).toNat ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)
    let truncPS (h : AmiceRing K) : PowerSeries.HasGaussNorm.subring K 1 :=
      ⟨PowerSeries.mk fun m : ℕ ↦ h.coeff (-(N : ℤ) + m),
        PowerSeries.HasGaussNorm.mem_subring_one_iff.mpr
          ⟨‖h‖, Set.forall_mem_range.mpr fun m ↦ by simpa using norm_coeff_le_norm h _⟩⟩
    let truncAmice (h : AmiceRing K) : AmiceRing K := ZInv ^ N * ofBoundedPowerSeries (truncPS h)
    have htrunc_coeff (h : AmiceRing K) (k : ℤ) :
        (truncAmice h).coeff k = if -(N : ℤ) ≤ k then h.coeff k else 0 := by
      dsimp [truncAmice, truncPS]
      rw [ZInv_pow, coeff_mul, tsum_eq_single (-(N : ℤ)) (fun r hr ↦ by simp [hr])]
      simp only [coeff_monomial_self, one_mul, coeff_ofBoundedPowerSeries]
      split_ifs <;> first | (simp only [PowerSeries.coeff_mk]; congr 1; omega) | omega | rfl
    have herr {h : AmiceRing K} {Nh : ℕ}
        (hNh : ∀ m ≥ Nh, dist (h.coeff (-(m : ℤ))) 0 < ε / M) (hle : Nh ≤ N) :
        ‖truncAmice h - h‖ ≤ ε / M := norm_le_iff.mpr fun k ↦ by
      rw [coeff_sub, htrunc_coeff]; split_ifs
      · rw [sub_self, norm_zero]; exact hδ.le
      · rw [zero_sub, norm_neg]; exact (norm_coeff_lt_of_le_neg hNh (k := k) (by omega)).le
    have hfN_norm : ‖truncAmice f‖ ≤ M := norm_le_iff.mpr fun k ↦ by
      rw [htrunc_coeff]; split_ifs
      · exact (norm_coeff_le_norm f k).trans ((le_max_left _ _).trans (le_max_left _ _))
      · rw [norm_zero]; exact hM.le
    have hdiff : ‖truncAmice f * truncAmice g - f * g‖ ≤ ε := by
      rw [show truncAmice f * truncAmice g - f * g =
        truncAmice f * (truncAmice g - g) + (truncAmice f - f) * g by ring]
      exact (norm_add_le_max _ _).trans (max_le
        ((norm_mul_le _ _).trans ((mul_le_mul hfN_norm (herr hN₂ hNN₂)
          (norm_nonneg _) hM.le).trans_eq (mul_div_cancel₀ ε hM.ne')))
        ((norm_mul_le _ _).trans ((mul_le_mul (herr hN₁ hNN₁)
          ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _) hδ.le).trans_eq
          (div_mul_cancel₀ ε hM.ne'))))
    have hiso (x : AmiceRing K) : ‖ZInv ^ (2 * N) * x‖ = ‖x‖ :=
      le_antisymm ((norm_mul_le _ _).trans (by simp [ZInv_pow])) <| by
        calc ‖x‖ = ‖Z ^ (2 * N) * (ZInv ^ (2 * N) * x)‖ := by
              rw [← mul_assoc, ← mul_pow, Z_mul_ZInv, one_pow, one_mul]
          _ ≤ ‖ZInv ^ (2 * N) * x‖ := (norm_mul_le _ _).trans (by simp [Z_pow])
    have hf_gn := PowerSeries.HasGaussNorm.mem_subring.mp (truncPS f).property
    have hg_gn := PowerSeries.HasGaussNorm.mem_subring.mp (truncPS g).property
    have hnorm_prod : ‖truncAmice f * truncAmice g‖ =
        ((truncPS f : K⟦X⟧).gaussNorm norm 1) * ((truncPS g : K⟦X⟧).gaussNorm norm 1) := by
      rw [show truncAmice f * truncAmice g =
          ZInv ^ (2 * N) * ofBoundedPowerSeries (truncPS f * truncPS g) by
          dsimp [truncAmice]; rw [map_mul, two_mul, pow_add]; ring,
        hiso, norm_ofBoundedPowerSeries, TauCeti.PowerSeries.HasGaussNorm.norm_eq_gaussNorm,
        Subring.coe_mul]
      exact gaussNorm_one_mul_of_hasGaussNorm hf_gn hg_gn
    have hle_gn (h : AmiceRing K) (idx : ℤ) (hidx : (-idx).toNat ≤ N) :
        ‖h.coeff idx‖ ≤ (truncPS h : K⟦X⟧).gaussNorm norm 1 := by
      rw [show h.coeff idx = (truncPS h : K⟦X⟧).coeff (idx + N).toNat by
        simp only [truncPS, PowerSeries.coeff_mk]; congr 1; omega]
      simpa using PowerSeries.le_gaussNorm norm 1 _
        (PowerSeries.HasGaussNorm.mem_subring.mp (truncPS h).property) (idx + N).toNat
    calc ‖f.coeff i‖ * ‖g.coeff j‖
        ≤ ((truncPS f : K⟦X⟧).gaussNorm norm 1) * ((truncPS g : K⟦X⟧).gaussNorm norm 1) :=
          mul_le_mul (hle_gn f i hNi) (hle_gn g j hNj) (norm_nonneg _)
            (PowerSeries.gaussNorm_nonneg norm 1 _ norm_nonneg)
      _ = ‖truncAmice f * truncAmice g‖ := hnorm_prod.symm
      _ = ‖f * g + (truncAmice f * truncAmice g - f * g)‖ := by congr 1; abel
      _ ≤ ‖f * g‖ + ε := (norm_add_le _ _).trans (add_le_add_right hdiff _)
  have h1 (i : ℤ) : ‖f.coeff i‖ * ‖g‖ ≤ ‖f * g‖ := by
    by_cases hfi : f.coeff i = 0; · simp [hfi]
    have hfi_pos := norm_pos_iff.mpr hfi
    exact (le_div_iff₀' hfi_pos).mp (norm_le_iff.mpr fun j ↦ (le_div_iff₀' hfi_pos).mpr (key i j))
  by_cases hg0 : ‖g‖ = 0; · simp [hg0]
  have hg_pos := (norm_nonneg g).lt_of_ne' hg0
  exact (le_div_iff₀ hg_pos).mp (norm_le_iff.mpr fun i ↦ (le_div_iff₀ hg_pos).mpr (h1 i))

instance instNormMulClass : NormMulClass (AmiceRing K) where norm_mul := AmiceRing.norm_mul

instance instNoZeroDivisors : NoZeroDivisors (AmiceRing K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hnorm : ‖a‖ * ‖b‖ = 0 := by rw [← norm_mul, h, norm_zero]
    exact (mul_eq_zero.mp hnorm).imp norm_eq_zero.mp norm_eq_zero.mp

instance instIsDomain : IsDomain (AmiceRing K) := NoZeroDivisors.to_isDomain (AmiceRing K)

end ConvolutionAndGaussMultiplicativity

section ChristolUnitsAndEmbeddings

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma isUnit_subring_of_constantCoeff_eq_one {G : K⟦X⟧}
    (h0 : G.coeff 0 = 1) (hbd : ∀ k : ℕ, ‖G.coeff k‖ ≤ 1) :
    ∃ H : PowerSeries.HasGaussNorm.subring K 1,
      (⟨G, PowerSeries.HasGaussNorm.mem_subring_one_iff.mpr ⟨1, Set.forall_mem_range.mpr hbd⟩⟩ :
        PowerSeries.HasGaussNorm.subring K 1) * H = 1 := by
  obtain ⟨U, rfl⟩ : IsUnit G := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    exact isUnit_one
  let H₀ : K⟦X⟧ := ↑U⁻¹
  have hmul : (U : K⟦X⟧) * H₀ = 1 := Units.mul_inv U
  have hHbd : ∀ k : ℕ, ‖H₀.coeff k‖ ≤ 1 := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
    rcases k with _ | k
    · have hc0 := congrArg (PowerSeries.coeff 0) hmul
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hc0
      dsimp only at hc0; rw [h0, one_mul, PowerSeries.coeff_one] at hc0; simp at hc0; simp [hc0]
    · have hck := congrArg (PowerSeries.coeff (k + 1)) hmul
      have hmem0 : (0, k + 1) ∈ Finset.antidiagonal (k + 1) :=
        Finset.mem_antidiagonal.mpr (zero_add (k + 1))
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim,
        ← Finset.insert_erase hmem0, Finset.sum_insert (Finset.notMem_erase _ _)] at hck
      dsimp only at hck; rw [h0, one_mul, add_eq_zero_iff_eq_neg] at hck; rw [hck, norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p hp ↦ ?_
      have := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hp)
      have hne := Finset.ne_of_mem_erase hp
      rw [norm_mul, ← mul_one (1 : ℝ)]
      exact mul_le_mul (hbd p.1)
        (ih p.2 (by_contra fun _ ↦ hne (Prod.ext (by omega) (by omega))))
        (norm_nonneg _) zero_le_one
  exact ⟨⟨H₀, PowerSeries.HasGaussNorm.mem_subring_one_iff.mpr
    ⟨1, Set.forall_mem_range.mpr hHbd⟩⟩, Subtype.ext hmul⟩

/-- If `f ∈ ofBoundedPowerSeries.range` is nonzero and attains its Gauss norm at degree `0`, then
`f` is a unit in `AmiceRing K` whose inverse also lies in `ofBoundedPowerSeries.range`. -/
theorem isUnit_and_inv_mem_range_of_norm_coeff_zero_eq_norm {f : AmiceRing K}
    (hrange : f ∈ (ofBoundedPowerSeries (K := K)).range) (hf : f ≠ 0) (h0 : ‖f.coeff 0‖ = ‖f‖) :
    ∃ g ∈ (ofBoundedPowerSeries (K := K)).range, f * g = 1 := by
  have hf0_ne : f.coeff 0 ≠ 0 := fun hc ↦ hf <| norm_eq_zero.mp (by rw [← h0, hc, norm_zero])
  obtain ⟨F, rfl⟩ := hrange
  let c : K := (F : K⟦X⟧).coeff 0
  have hc0 : c = (ofBoundedPowerSeries F).coeff 0 := by simp [c]
  have hc_ne : c ≠ 0 := hc0.symm ▸ hf0_ne
  let G : K⟦X⟧ := c⁻¹ • (F : K⟦X⟧)
  have hG0 : G.coeff 0 = 1 := by
    change (c⁻¹ • (F : K⟦X⟧)).coeff 0 = 1
    rw [PowerSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc_ne]
  have hGbd (k : ℕ) : ‖G.coeff k‖ ≤ 1 := by
    simp only [G, PowerSeries.coeff_smul, smul_eq_mul, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hc_ne), mul_one, hc0, h0]
    simpa using norm_coeff_le_norm (ofBoundedPowerSeries F) k
  obtain ⟨H, hGH⟩ := isUnit_subring_of_constantCoeff_eq_one hG0 hGbd
  let cH : K⟦X⟧ := c⁻¹ • (H : K⟦X⟧)
  have hcH_mem : cH ∈ PowerSeries.HasGaussNorm.subring K 1 := by
    obtain ⟨B, hB⟩ := PowerSeries.HasGaussNorm.mem_subring_one_iff.mp H.property
    exact PowerSeries.HasGaussNorm.mem_subring_one_iff.mpr ⟨‖c⁻¹‖ * max B 0,
      Set.forall_mem_range.mpr fun k ↦ by
        simp only [cH, PowerSeries.coeff_smul, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left ((hB ⟨k, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)⟩
  refine ⟨ofBoundedPowerSeries ⟨cH, hcH_mem⟩, ⟨⟨cH, hcH_mem⟩, rfl⟩, ?_⟩
  rw [← map_mul, ← map_one (ofBoundedPowerSeries (K := K))]; congr 1; apply Subtype.ext
  have hGH' : G * (H : K⟦X⟧) = 1 := congrArg Subtype.val hGH
  calc (F : K⟦X⟧) * cH = (c • G) * (c⁻¹ • (H : K⟦X⟧)) := by
        simp [G, cH, smul_smul, mul_inv_cancel₀ hc_ne]
    _ = (c * c⁻¹) • (G * (H : K⟦X⟧)) := smul_mul_smul_comm _ _ _ _
    _ = 1 := by rw [mul_inv_cancel₀ hc_ne, one_smul, hGH']

/-- **Christol's unit criterion** for the Amice ring: an element $f \in \mathcal{A}_K$ is a unit if
and only if $f \ne 0$ and its Gauss norm is attained by at least one Laurent coefficient. -/
theorem isUnit_iff_exists_norm_coeff_eq_norm (f : AmiceRing K) :
    IsUnit f ↔ f ≠ 0 ∧ ∃ n : ℤ, ‖f.coeff n‖ = ‖f‖ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    refine ⟨u.ne_zero, by_contra fun hno ↦ ?_⟩; push Not at hno
    have hmul : (u : AmiceRing K) * ↑u⁻¹ = 1 := Units.mul_inv u
    have hnorm_prod : ‖(u : AmiceRing K)‖ * ‖(↑u⁻¹ : AmiceRing K)‖ = 1 := by
      rw [← norm_mul, hmul, norm_one]
    let w : ℤ → ℝ := fun k ↦ ‖(u : AmiceRing K).coeff k * (↑u⁻¹ : AmiceRing K).coeff (-k)‖
    have hlt_all (k : ℤ) : w k < 1 := by
      dsimp [w]; rw [norm_mul]
      have h1 := (norm_coeff_le_norm (u : AmiceRing K) k).lt_of_ne (hno k)
      have h2 := norm_coeff_le_norm (↑u⁻¹ : AmiceRing K) (-k)
      by_cases h20 : ‖(↑u⁻¹ : AmiceRing K).coeff (-k)‖ = 0
      · rw [h20, mul_zero]; exact zero_lt_one
      · exact (mul_lt_mul_of_pos_right h1 ((norm_nonneg _).lt_of_ne' h20)).trans_le
          ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq hnorm_prod)
    have hfin : {k : ℤ | (1 / 2 : ℝ) ≤ w k}.Finite := by
      have hev := (tendsto_cofinite_mul_coeff (u : AmiceRing K) ↑u⁻¹ 0).eventually
        (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 1 / 2))
      rw [eventually_cofinite] at hev
      refine hev.subset fun k hk hlt ↦ ?_
      simp only [dist_zero_right, zero_sub] at hlt
      exact not_le_of_gt hlt hk
    let T : Finset ℝ := insert (1 / 2 : ℝ) (hfin.toFinset.image w)
    let ρ : ℝ := T.max' (Finset.insert_nonempty _ _)
    have hρ0 : 0 ≤ ρ := (by positivity : (0 : ℝ) ≤ 1 / 2).trans
      (Finset.le_max' T (1 / 2) (Finset.mem_insert_self _ _))
    have hρ1 : ρ < 1 := (Finset.max'_lt_iff T _).mpr fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr'; · norm_num
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr'; exact hlt_all k
    have hc0 : (1 : K) = ∑' k : ℤ, (u : AmiceRing K).coeff k * (↑u⁻¹ : AmiceRing K).coeff (-k) := by
      have h1 := congrArg (fun x : AmiceRing K ↦ x.coeff 0) hmul
      rw [coeff_mul, coeff_one] at h1; simpa using h1.symm
    refine hρ1.not_ge <| (norm_one (α := K)).symm.trans_le <| (congrArg norm hc0).trans_le <|
      IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hρ0 fun k ↦ ?_
    by_cases hk : k ∈ hfin.toFinset
    · exact Finset.le_max' T _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
    · have hk' : ‖(u : AmiceRing K).coeff k * (↑u⁻¹ : AmiceRing K).coeff (-k)‖ < 1 / 2 := by
        simpa [w, not_le] using hk
      exact hk'.le.trans (Finset.le_max' T (1 / 2) (Finset.mem_insert_self _ _))
  · rintro ⟨hf, n₀, hn₀⟩
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp f.tendsto_neg_coeff (‖f‖ / 2) (half_pos hf_pos)
    have hbdd : ∃ b : ℤ, ∀ z : ℤ, ‖f.coeff z‖ = ‖f‖ → b ≤ z := ⟨-(M₀ : ℤ), fun z hz ↦
      by_contra fun _ ↦ by linarith [norm_coeff_lt_of_le_neg hM₀ (k := z) (by omega)]⟩
    obtain ⟨m₀, hm₀, hmin⟩ := Int.exists_least_of_bdd hbdd ⟨n₀, hn₀⟩
    have hfm₀ : f.coeff m₀ ≠ 0 := fun hc ↦ hf_pos.ne (by rw [← hm₀, hc, norm_zero])
    let u : AmiceRing K := monomial (-m₀) (f.coeff m₀)⁻¹
    have hu_unit : IsUnit (monomial m₀ (f.coeff m₀)) :=
      ⟨⟨monomial m₀ (f.coeff m₀), u,
        by rw [monomial_mul_monomial]; simp [mul_inv_cancel₀ hfm₀]; rfl,
        by rw [monomial_mul_monomial]; simp [inv_mul_cancel₀ hfm₀]; rfl⟩, rfl⟩
    let g : AmiceRing K := u * f
    have hg_coeff (n : ℤ) : g.coeff n = (f.coeff m₀)⁻¹ * f.coeff (n + m₀) := by
      dsimp [g, u]; rw [coeff_mul, tsum_eq_single (-m₀) (fun k hk ↦ by simp [hk])]
      simp [sub_neg_eq_add]
    have hg0 : g.coeff 0 = 1 := by simp [hg_coeff, inv_mul_cancel₀ hfm₀]
    have hg_norm : ‖g‖ = 1 := le_antisymm (norm_le_iff.mpr fun n ↦ by
      rw [hg_coeff, norm_mul, norm_inv, hm₀]
      exact inv_mul_le_one_of_le₀ (norm_coeff_le_norm f _) (norm_nonneg f))
      (by simpa [hg0] using norm_coeff_le_norm g 0)
    have hg_lt (n : ℤ) (hn : n < 0) : ‖g.coeff n‖ < 1 := by
      have hstrict := (norm_coeff_le_norm f (n + m₀)).lt_of_ne fun heq ↦
        (by omega : ¬ (m₀ ≤ n + m₀)) (hmin _ heq)
      rwa [hg_coeff, norm_mul, norm_inv, hm₀, inv_mul_lt_iff₀ hf_pos, mul_one]
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp g.tendsto_neg_coeff (1 / 2) (by positivity)
    let T : Finset ℝ := insert (1 / 2 : ℝ) ((Finset.Ico (-(M₁ : ℤ)) 0).image fun n ↦ ‖g.coeff n‖)
    let ρ : ℝ := T.max' (Finset.insert_nonempty _ _)
    have hρ1 : ρ < 1 := (Finset.max'_lt_iff T _).mpr fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr'; · norm_num
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr'; exact hg_lt n (Finset.mem_Ico.mp hn).2
    have hρ0 : 0 ≤ ρ := (by positivity : (0 : ℝ) ≤ 1 / 2).trans
      (Finset.le_max' T (1 / 2) (Finset.mem_insert_self _ _))
    let G_pos : PowerSeries.HasGaussNorm.subring K 1 := ⟨PowerSeries.mk fun k : ℕ ↦ g.coeff k,
      PowerSeries.HasGaussNorm.mem_subring_one_iff.mpr ⟨1, Set.forall_mem_range.mpr fun k ↦ by
        simpa using (norm_coeff_le_norm g k).trans hg_norm.le⟩⟩
    let g_pos : AmiceRing K := ofBoundedPowerSeries G_pos
    have hg_pos_0 : g_pos.coeff 0 = 1 := by simp [g_pos, G_pos, hg0]
    have hg_pos_norm : ‖g_pos‖ = 1 := le_antisymm (norm_le_iff.mpr fun n ↦ by
      rw [coeff_ofBoundedPowerSeries]; split_ifs
      · simpa [G_pos] using (norm_coeff_le_norm g n.toNat).trans hg_norm.le
      · simp) (by simpa [hg_pos_0] using norm_coeff_le_norm g_pos 0)
    obtain ⟨g_pos_inv, _, hmul_pos⟩ := isUnit_and_inv_mem_range_of_norm_coeff_zero_eq_norm
      (f := g_pos) ⟨G_pos, rfl⟩
      (fun h ↦ zero_ne_one (α := K) (by rw [← hg_pos_0, h, coeff_zero]))
      (by rw [hg_pos_0, norm_one, hg_pos_norm])
    have hnorm_pos_inv : ‖g_pos_inv‖ = 1 := by
      have h1 : ‖g_pos‖ * ‖g_pos_inv‖ = 1 := by rw [← norm_mul, hmul_pos, norm_one]
      rwa [hg_pos_norm, one_mul] at h1
    let g_neg : AmiceRing K := g - g_pos
    have hg_neg_norm : ‖g_neg‖ ≤ ρ := norm_le_iff.mpr fun n ↦ by
      change ‖g.coeff n - (ofBoundedPowerSeries G_pos).coeff n‖ ≤ ρ
      rw [coeff_ofBoundedPowerSeries]; split_ifs with hn
      · simp [G_pos, Int.toNat_of_nonneg hn, hρ0]
      · simp only [sub_zero]
        by_cases hM : -(M₁ : ℤ) ≤ n
        · exact Finset.le_max' T _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨hM, not_le.mp hn⟩)))
        · exact (norm_coeff_lt_of_le_neg hM₁ (k := n) (by omega)).le.trans
            (Finset.le_max' T (1 / 2) (Finset.mem_insert_self _ _))
    have hu1 : IsUnit (1 + g_pos_inv * g_neg) := by
      simpa [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one (x := -(g_pos_inv * g_neg))
        (by rw [norm_neg, norm_mul, hnorm_pos_inv, one_mul]; exact hg_neg_norm.trans_lt hρ1)
    have hu_pos : IsUnit g_pos :=
      ⟨⟨g_pos, g_pos_inv, hmul_pos, mul_comm g_pos_inv g_pos ▸ hmul_pos⟩, rfl⟩
    have hg_eq : g = g_pos * (1 + g_pos_inv * g_neg) := by
      rw [mul_add, mul_one, ← mul_assoc, hmul_pos, one_mul]; dsimp [g_neg]; abel
    have hf_eq : f = monomial m₀ (f.coeff m₀) * g := by
      dsimp [g, u]; rw [← mul_assoc, monomial_mul_monomial]
      simp only [add_neg_cancel, mul_inv_cancel₀ hfm₀]; exact (one_mul f).symm
    exact hf_eq ▸ hu_unit.mul (hg_eq ▸ hu_pos.mul hu1)

/-- Canonical $K$-algebra embedding of polynomials $K[X] \hookrightarrow \mathcal{A}_K$ sending
$X \mapsto Z$. -/
noncomputable def ofPolynomial : K[X] →ₐ[K] AmiceRing K := Polynomial.aeval Z

theorem ofPolynomial_def (P : K[X]) : ofPolynomial P = Polynomial.aeval Z P := rfl

@[simp] theorem ofPolynomial_X : ofPolynomial (Polynomial.X : K[X]) = Z := Polynomial.aeval_X Z

@[simp] theorem ofPolynomial_C (c : K) :
    ofPolynomial (Polynomial.C c) = algebraMap K (AmiceRing K) c := Polynomial.aeval_C Z c

@[simp] theorem coeff_ofPolynomial (P : K[X]) (n : ℤ) :
    (ofPolynomial P).coeff n = if 0 ≤ n then P.coeff n.toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq]; split_ifs <;> simp
  | monomial m a =>
    rw [ofPolynomial_def, Polynomial.aeval_monomial, algebraMap_def, Z_pow,
      monomial_mul_monomial, zero_add, mul_one, coeff_monomial]
    by_cases hn : 0 ≤ n
    · by_cases hnm : n = (m : ℤ)
      · subst hnm; simp
      · simp [hn, hnm, Polynomial.coeff_monomial, show m ≠ n.toNat by omega]
    · simp [hn, show n ≠ (m : ℤ) by omega]

theorem ofPolynomial_eq_ofBoundedPowerSeries (P : K[X]) :
    ofPolynomial P = ofBoundedPowerSeries
      ⟨(P : K⟦X⟧), PowerSeries.IsRestricted.subring_le_hasGaussNormSubring
        (TauCeti.PowerSeries.isRestricted_polynomial P)⟩ := by ext n; simp

/-- `ofPolynomial P` has Gauss norm equal to the unit-radius polynomial Gauss norm of `P`. -/
@[simp] theorem norm_ofPolynomial (P : K[X]) :
    ‖ofPolynomial P‖ =
      P.gaussNorm (NormMulClass.isAbsoluteValue_norm (α := K)).toAbsoluteValue 1 := by
  rw [ofPolynomial_eq_ofBoundedPowerSeries, norm_ofBoundedPowerSeries,
    TauCeti.PowerSeries.HasGaussNorm.norm_eq_gaussNorm]
  exact Polynomial.gaussNorm_coe_powerSeries
    (NormMulClass.isAbsoluteValue_norm (α := K)).toAbsoluteValue P zero_le_one

theorem ofPolynomial_injective : Function.Injective (ofPolynomial (K := K)) := fun _ _ h ↦ by
  ext m; simpa using congrArg (fun f : AmiceRing K ↦ f.coeff m) h

/-- Every nonzero polynomial $P \in K[X] \setminus \{0\}$ maps to a unit in `AmiceRing K`. -/
theorem isUnit_ofPolynomial {P : K[X]} (hP : P ≠ 0) : IsUnit (ofPolynomial P) := by
  rw [isUnit_iff_exists_norm_coeff_eq_norm]
  refine ⟨fun h0 ↦ hP (ofPolynomial_injective (h0.trans (map_zero _).symm)), ?_⟩
  obtain ⟨m, hm⟩ := Polynomial.exists_eq_gaussNorm
    (NormMulClass.isAbsoluteValue_norm (α := K)).toAbsoluteValue 1 P
  exact ⟨(m : ℤ), by rw [norm_ofPolynomial, hm, coeff_ofPolynomial]; simp⟩

/-- Non-zero-divisors in $K[X]$ map to units in `AmiceRing K`. -/
theorem isUnit_ofPolynomial_nonZeroDivisors (y : K[X]⁰) : IsUnit (ofPolynomial (y : K[X])) :=
  isUnit_ofPolynomial (mem_nonZeroDivisors_iff_ne_zero.mp y.property)

/-- Canonical $K$-algebra embedding of rational functions
$\mathrm{RatFunc}\,K \hookrightarrow \mathcal{A}_K$ induced by localization at
$K[X] \setminus \{0\}$. -/
noncomputable def ofRatFunc : RatFunc K →ₐ[K] AmiceRing K where
  __ := IsLocalization.lift (M := K[X]⁰) (S := RatFunc K)
    (g := (ofPolynomial (K := K)).toRingHom) isUnit_ofPolynomial_nonZeroDivisors
  commutes' c := by
    have halg : algebraMap K (RatFunc K) c = algebraMap K[X] (RatFunc K) (Polynomial.C c) := rfl
    change IsLocalization.lift isUnit_ofPolynomial_nonZeroDivisors (algebraMap K (RatFunc K) c) = _
    rw [halg, IsLocalization.lift_eq]; exact ofPolynomial_C c

@[simp] theorem ofRatFunc_algebraMap (P : K[X]) :
    ofRatFunc (algebraMap K[X] (RatFunc K) P) = ofPolynomial P :=
  IsLocalization.lift_eq (S := RatFunc K) isUnit_ofPolynomial_nonZeroDivisors P

@[simp] theorem ofRatFunc_C (c : K) :
    ofRatFunc (RatFunc.C c) = algebraMap K (AmiceRing K) c := by
  rw [← RatFunc.algebraMap_C, ofRatFunc_algebraMap, ofPolynomial_C]

@[simp] theorem ofRatFunc_X : ofRatFunc (RatFunc.X : RatFunc K) = Z := by
  rw [← RatFunc.algebraMap_X, ofRatFunc_algebraMap, ofPolynomial_X]

theorem ofRatFunc_div_mul_ofPolynomial (P : K[X]) {Q : K[X]} (hQ : Q ≠ 0) :
    ofPolynomial Q * ofRatFunc (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) =
      ofPolynomial P := by
  rw [← ofRatFunc_algebraMap Q, ← map_mul, mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero hQ),
    ofRatFunc_algebraMap]

/-- `ofRatFunc` is injective. -/
theorem ofRatFunc_injective : Function.Injective (ofRatFunc (K := K)) :=
  (ofRatFunc (K := K)).toRingHom.injective

/-- For $P, Q \in K[X]$ with $Q \ne 0$, the Gauss norm of `ofRatFunc (P / Q)` is the quotient of
the unit-radius Gauss norms of $P$ and $Q$. -/
theorem norm_ofRatFunc_div (P : K[X]) {Q : K[X]} (hQ : Q ≠ 0) :
    ‖ofRatFunc (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q)‖ =
      P.gaussNorm (NormMulClass.isAbsoluteValue_norm (α := K)).toAbsoluteValue 1 /
        Q.gaussNorm (NormMulClass.isAbsoluteValue_norm (α := K)).toAbsoluteValue 1 := by
  have hmul := congrArg norm (ofRatFunc_div_mul_ofPolynomial P hQ)
  rw [norm_mul, norm_ofPolynomial, norm_ofPolynomial] at hmul
  let vK := (NormMulClass.isAbsoluteValue_norm (α := K)).toAbsoluteValue
  have hQ_norm : Q.gaussNorm vK 1 ≠ 0 :=
    fun h0 ↦ hQ <| (Polynomial.gaussNorm_eq_zero_iff vK Q (fun _ ↦ vK.eq_zero.mp) one_pos).mp h0
  exact eq_div_of_mul_eq hQ_norm ((mul_comm _ (Q.gaussNorm vK 1)).trans hmul)

section Functoriality

variable {L : Type v} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
  (φ : K →+* L) (hφ : ∀ x, ‖φ x‖ = ‖x‖)

/-- Isometric functoriality of `AmiceRing` along a norm-preserving field homomorphism
$\varphi \colon K \to L$. -/
noncomputable def map : AmiceRing K →+* AmiceRing L where
  toFun f :=
    { coeff := fun n ↦ φ (f.coeff n)
      tendsto_neg_coeff := by
        have hcont : Continuous φ := (Isometry.of_dist_eq fun x y ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub, hφ]).continuous
        simpa [Function.comp_def] using (hcont.tendsto 0).comp f.tendsto_neg_coeff
      bddAbove_norm_coeff := by
        obtain ⟨B, hB⟩ := f.bddAbove_norm_coeff
        exact ⟨B, Set.forall_mem_range.mpr fun n ↦ by rw [hφ]; exact hB ⟨n, rfl⟩⟩ }
  map_one' := ext fun n ↦ by
    change φ ((1 : AmiceRing K).coeff n) = (1 : AmiceRing L).coeff n
    rw [coeff_one, coeff_one]; split_ifs <;> simp
  map_zero' := ext fun _ ↦ map_zero φ
  map_add' f g := ext fun n ↦ map_add φ (f.coeff n) (g.coeff n)
  map_mul' f g := ext fun n ↦ by
    have hcont : Continuous φ := (Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hφ]).continuous
    change φ (∑' k : ℤ, f.coeff k * g.coeff (n - k)) =
      ∑' k : ℤ, φ (f.coeff k) * φ (g.coeff (n - k))
    rw [← ((summable_coeff_mul_coeff f g n).hasSum.map φ hcont).tsum_eq]
    exact tsum_congr fun _ ↦ map_mul φ _ _

@[simp] theorem coeff_map (f : AmiceRing K) (n : ℤ) :
    (AmiceRing.map φ hφ f).coeff n = φ (f.coeff n) := rfl

@[simp] theorem norm_map (f : AmiceRing K) : ‖AmiceRing.map φ hφ f‖ = ‖f‖ := by
  simp only [norm_def, coeff_map, hφ]

theorem isometry_map : Isometry (AmiceRing.map φ hφ) :=
  Isometry.of_dist_eq fun _ _ ↦ by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_map φ hφ]

@[continuity, fun_prop]
theorem continuous_map : Continuous (AmiceRing.map φ hφ) := (isometry_map φ hφ).continuous

@[simp] theorem map_monomial (n : ℤ) (a : K) :
    AmiceRing.map φ hφ (monomial n a) = monomial n (φ a) := by
  ext k; by_cases h : k = n <;> simp [h]

@[simp] theorem map_Z : AmiceRing.map φ hφ Z = Z := by simp [Z]

@[simp] theorem map_ZInv : AmiceRing.map φ hφ ZInv = ZInv := by simp [ZInv]

theorem map_ofPolynomial (P : K[X]) :
    AmiceRing.map φ hφ (ofPolynomial P) = ofPolynomial (P.map φ) := by
  ext n; rw [coeff_map, coeff_ofPolynomial, coeff_ofPolynomial]; split_ifs <;> simp

theorem map_ofRatFunc (r : RatFunc K) :
    AmiceRing.map φ hφ (ofRatFunc r) =
      ofRatFunc (RatFunc.mapRingHom (Polynomial.mapRingHom φ)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (fun _ _ h ↦ Polynomial.map_injective φ φ.injective h)) r) := by
  have hden : r.denom.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr r.denom_ne_zero
  have hrel : ofPolynomial r.denom * ofRatFunc r = ofPolynomial r.num := by
    conv_lhs => rhs; rw [← r.num_div_denom]
    exact ofRatFunc_div_mul_ofPolynomial r.num r.denom_ne_zero
  apply mul_left_cancel₀ (isUnit_ofPolynomial hden).ne_zero
  rw [← map_ofPolynomial φ hφ r.denom, ← map_mul, hrel, map_ofPolynomial]
  have hr_eq : RatFunc.mapRingHom (Polynomial.mapRingHom φ)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (fun _ _ h ↦ Polynomial.map_injective φ φ.injective h)) r =
      algebraMap L[X] (RatFunc L) (r.num.map φ) /
      algebraMap L[X] (RatFunc L) (r.denom.map φ) := by
    conv_lhs => rw [← r.num_div_denom]
    rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]; rfl
  rw [hr_eq, map_ofPolynomial, ofRatFunc_div_mul_ofPolynomial (r.num.map φ) hden]

end Functoriality

end ChristolUnitsAndEmbeddings

section Derivations

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- Auxiliary raw formal derivative on `AmiceRing K` before bundling as a `Derivation`. -/
def derivFun (f : AmiceRing K) : AmiceRing K where
  coeff n := ((n + 1 : ℤ) : K) * f.coeff (n + 1)
  tendsto_neg_coeff := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_neg_coeff ε hε
    refine ⟨N + 1, fun m hm ↦ ?_⟩; rw [dist_zero_right, norm_mul]
    exact (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_intCast_le_one K _)
      (norm_nonneg _)).trans_lt (by
        rw [one_mul]; exact norm_coeff_lt_of_le_neg hN (k := -(m : ℤ) + 1) (by omega))
  bddAbove_norm_coeff := ⟨‖f‖, Set.forall_mem_range.mpr fun n ↦ (norm_mul _ _).le.trans <|
    (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_intCast_le_one K _)
      (norm_nonneg _)).trans (by rw [one_mul]; exact norm_coeff_le_norm f (n + 1))⟩

omit [CompleteSpace K] in
/-- Auxiliary raw Euler derivative on `AmiceRing K` before bundling as a `Derivation`. -/
def eulerDerivFun (f : AmiceRing K) : AmiceRing K where
  coeff n := (n : K) * f.coeff n
  tendsto_neg_coeff := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_neg_coeff ε hε
    refine ⟨N, fun m hm ↦ ?_⟩; rw [dist_zero_right, norm_mul]
    exact (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_intCast_le_one K _)
      (norm_nonneg _)).trans_lt (by rw [one_mul]; simpa [dist_zero_right] using hN m hm)
  bddAbove_norm_coeff := ⟨‖f‖, Set.forall_mem_range.mpr fun n ↦ (norm_mul _ _).le.trans <|
    (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_intCast_le_one K _)
      (norm_nonneg _)).trans (by rw [one_mul]; exact norm_coeff_le_norm f n)⟩

/-- The formal $K$-derivation $\frac{d}{dZ}$ on `AmiceRing K`, sending
$\sum_{n \in \mathbb{Z}} a_n Z^n \mapsto \sum_{n \in \mathbb{Z}} (n + 1) a_{n + 1} Z^n$. -/
noncomputable def deriv : Derivation K (AmiceRing K) (AmiceRing K) where
  toFun := derivFun
  map_add' _ _ := ext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := ext fun _ ↦ by simp only [derivFun, RingHom.id_apply, coeff_smul]; ring
  map_one_eq_zero' := ext fun n ↦ by
    change ((n + 1 : ℤ) : K) * (if n + 1 = 0 then 1 else 0) = 0; split_ifs with h <;> simp [h]
  leibniz' f g := ext fun n ↦ by
    change ((n + 1 : ℤ) : K) * (∑' k : ℤ, f.coeff k * g.coeff (n + 1 - k)) =
      (f * derivFun g).coeff n + (g * derivFun f).coeff n
    rw [← tsum_mul_left, coeff_mul, coeff_mul]
    have hsplit : (fun k : ℤ ↦ ((n + 1 : ℤ) : K) * (f.coeff k * g.coeff (n + 1 - k))) =
        fun k : ℤ ↦ f.coeff k * (derivFun g).coeff (n - k) +
          (eulerDerivFun f).coeff k * g.coeff (n + 1 - k) := by
      ext k; simp only [derivFun, eulerDerivFun]
      rw [show ((n + 1 : ℤ) : K) = ((n - k + 1 : ℤ) : K) + (k : K) by push_cast; ring,
        show n + 1 - k = n - k + 1 by omega]; ring
    rw [hsplit, (summable_coeff_mul_coeff f (derivFun g) n).tsum_add
      (summable_coeff_mul_coeff (eulerDerivFun f) g (n + 1))]
    congr 1; rw [← (Equiv.subLeft (n + 1)).tsum_eq]
    exact tsum_congr fun k ↦ by
      simp only [Equiv.subLeft_apply, derivFun, eulerDerivFun]
      rw [show n + 1 - (n + 1 - k) = k by omega, show n + 1 - k = n - k + 1 by omega, mul_comm]

@[simp] theorem coeff_deriv (f : AmiceRing K) (n : ℤ) :
    (deriv f).coeff n = ((n + 1 : ℤ) : K) * f.coeff (n + 1) := rfl

/-- `deriv` is contracting (`‖deriv f‖ ≤ ‖f‖`) with respect to the Gauss norm. -/
theorem norm_deriv_le (f : AmiceRing K) : ‖deriv f‖ ≤ ‖f‖ :=
  norm_le_iff.mpr fun n ↦ (norm_mul _ _).le.trans <|
    (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_intCast_le_one K _)
      (norm_nonneg _)).trans (by rw [one_mul]; exact norm_coeff_le_norm f (n + 1))

@[continuity, fun_prop]
theorem continuous_deriv : Continuous (deriv : AmiceRing K → AmiceRing K) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_deriv_le (f - g)).continuous

@[simp] theorem deriv_monomial (n : ℤ) (a : K) :
    deriv (monomial n a) = monomial (n - 1) ((n : K) * a) := by
  ext k; rw [coeff_deriv, coeff_monomial, coeff_monomial]
  by_cases hk : k = n - 1
  · subst hk
    rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    congr 2; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk (by omega)).elim,
      ite_eq_right_iff.mpr fun h ↦ (hk h).elim, mul_zero]

@[simp] theorem deriv_Z : deriv (Z : AmiceRing K) = 1 := by rw [Z, deriv_monomial]; norm_num; rfl

/-- Compatibility of `deriv` with `PowerSeries.derivative` on bounded formal power series. -/
theorem deriv_ofBoundedPowerSeries (F : PowerSeries.HasGaussNorm.subring K 1) :
    ∃ G : PowerSeries.HasGaussNorm.subring K 1,
      (G : K⟦X⟧) = PowerSeries.derivative (F : K⟦X⟧) ∧
      deriv (ofBoundedPowerSeries F) = ofBoundedPowerSeries G := by
  have hmem : PowerSeries.derivative (F : K⟦X⟧) ∈ PowerSeries.HasGaussNorm.subring K 1 :=
    PowerSeries.HasGaussNorm.mem_subring_one_iff.mpr ⟨‖F‖, Set.forall_mem_range.mpr fun m ↦ by
      rw [PowerSeries.coeff_derivative, mul_comm, norm_mul,
        show ((m : K) + 1) = ((m + 1 : ℕ) : K) by push_cast; rfl]
      exact (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one K _)
        (norm_nonneg _)).trans (by
          rw [one_mul]; simpa using TauCeti.PowerSeries.HasGaussNorm.norm_coeff_mul_pow_le F _)⟩
  refine ⟨⟨PowerSeries.derivative (F : K⟦X⟧), hmem⟩, rfl, ext fun n ↦ ?_⟩
  rw [coeff_deriv, coeff_ofBoundedPowerSeries, coeff_ofBoundedPowerSeries]; dsimp only
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, ite_eq_left_iff.mpr fun h ↦ (h hn).elim,
      show (n + 1).toNat = n.toNat + 1 by omega,
      show ((n + 1 : ℤ) : K) = (n.toNat : K) + 1 by
        rw [show n + 1 = (n.toNat : ℤ) + 1 by omega, Int.cast_add, Int.cast_natCast, Int.cast_one],
      PowerSeries.coeff_derivative, mul_comm]
  · by_cases hn1 : 0 ≤ n + 1
    · obtain rfl : n = -1 := by omega
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hn1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hn h).elim,
        mul_zero]

/-- `deriv` commutes with the polynomial embedding `ofPolynomial`. -/
theorem deriv_ofPolynomial (P : K[X]) : deriv (ofPolynomial P) = ofPolynomial P.derivative := by
  obtain ⟨G, hG, hderiv⟩ := deriv_ofBoundedPowerSeries
    ⟨(P : K⟦X⟧), PowerSeries.IsRestricted.subring_le_hasGaussNormSubring
      (TauCeti.PowerSeries.isRestricted_polynomial P)⟩
  rw [ofPolynomial_eq_ofBoundedPowerSeries P, hderiv]; ext n
  rw [coeff_ofBoundedPowerSeries, coeff_ofPolynomial, hG]
  split_ifs <;> simp [Polynomial.coeff_coe, PowerSeries.coeff_derivative,
    Polynomial.coeff_derivative]

/-- `deriv` commutes with the rational-function embedding `ofRatFunc` and `RatFunc.deriv`. -/
theorem deriv_ofRatFunc (r : RatFunc K) : deriv (ofRatFunc r) = ofRatFunc (RatFunc.deriv r) := by
  have hrel : ofPolynomial r.denom * ofRatFunc r = ofPolynomial r.num := by
    conv_lhs => rhs; rw [← r.num_div_denom]
    exact ofRatFunc_div_mul_ofPolynomial r.num r.denom_ne_zero
  have hdiff := congrArg deriv hrel
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_ofPolynomial, deriv_ofPolynomial] at hdiff
  apply mul_left_cancel₀ (isUnit_ofPolynomial (pow_ne_zero 2 r.denom_ne_zero)).ne_zero
  rw [RatFunc.deriv_def, ofRatFunc_div_mul_ofPolynomial _ (pow_ne_zero 2 r.denom_ne_zero),
    map_sub, map_mul, map_mul, pow_two, map_mul]
  linear_combination ofPolynomial r.denom * hdiff - ofPolynomial r.denom.derivative * hrel

/-- The Euler (logarithmic) $K$-derivation $Z \frac{d}{dZ}$ on `AmiceRing K`, sending
$\sum_{n \in \mathbb{Z}} a_n Z^n \mapsto \sum_{n \in \mathbb{Z}} n a_n Z^n$. -/
noncomputable def eulerDeriv : Derivation K (AmiceRing K) (AmiceRing K) where
  toFun := eulerDerivFun
  map_add' _ _ := ext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := ext fun _ ↦ by simp only [eulerDerivFun, RingHom.id_apply, coeff_smul]; ring
  map_one_eq_zero' := ext fun n ↦ by
    change (n : K) * (if n = 0 then 1 else 0) = 0; split_ifs with h <;> simp [h]
  leibniz' f g := by
    change eulerDerivFun (f * g) = f * eulerDerivFun g + g * eulerDerivFun f
    have heq (h : AmiceRing K) : eulerDerivFun h = Z * deriv h := ext fun n ↦ by
      simp only [eulerDerivFun, coeff_Z_mul, coeff_deriv]; congr 2 <;> omega
    rw [heq (f * g), heq g, heq f, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

@[simp] theorem coeff_eulerDeriv (f : AmiceRing K) (n : ℤ) :
    (eulerDeriv f).coeff n = (n : K) * f.coeff n := rfl

theorem eulerDeriv_eq_Z_mul_deriv (f : AmiceRing K) : eulerDeriv f = Z * deriv f := by
  ext n; rw [coeff_eulerDeriv, coeff_Z_mul, coeff_deriv]; congr 2 <;> omega

/-- `eulerDeriv` is contracting (`‖eulerDeriv f‖ ≤ ‖f‖`) with respect to the Gauss norm. -/
theorem norm_eulerDeriv_le (f : AmiceRing K) : ‖eulerDeriv f‖ ≤ ‖f‖ := by
  rw [eulerDeriv_eq_Z_mul_deriv, norm_mul, norm_Z, one_mul]; exact norm_deriv_le f

@[continuity, fun_prop]
theorem continuous_eulerDeriv : Continuous (eulerDeriv : AmiceRing K → AmiceRing K) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_eulerDeriv_le (f - g)).continuous

@[simp] theorem eulerDeriv_Z : eulerDeriv (Z : AmiceRing K) = Z := by
  rw [eulerDeriv_eq_Z_mul_deriv, deriv_Z, mul_one]

/-- Over a complete ultrametric field `K` of characteristic zero, the kernel of `deriv` on
`AmiceRing K` is precisely the image of `algebraMap K (AmiceRing K)`. -/
theorem deriv_eq_zero_iff [CharZero K] (f : AmiceRing K) :
    deriv f = 0 ↔ f ∈ Set.range (algebraMap K (AmiceRing K)) := by
  refine ⟨fun hf ↦ ⟨f.coeff 0, ext fun n ↦ ?_⟩, fun ⟨c, hc⟩ ↦ hc ▸ deriv.map_algebraMap c⟩
  rw [coeff_algebraMap]; split_ifs with hn
  · subst hn; rfl
  · have hcoeff := congrArg (fun x : AmiceRing K ↦ x.coeff (n - 1)) hf
    simp only [coeff_deriv, coeff_zero, show n - 1 + 1 = n by omega] at hcoeff
    exact ((mul_eq_zero.mp hcoeff).resolve_left (Int.cast_ne_zero.mpr hn)).symm

end Derivations

section PadicWitnesses

variable (p : ℕ) [Fact p.Prime]

/-- Over $\mathbb{Q}_p$, the inverse indeterminate $Z^{-1} \in \mathcal{A}_{\mathbb{Q}_p}$ does not
lie in the range of `ofBoundedPowerSeries`. -/
theorem ZInv_notMem_range_ofBoundedPowerSeries_padic :
    (ZInv : AmiceRing ℚ_[p]) ∉ (ofBoundedPowerSeries (K := ℚ_[p])).range := by
  rw [mem_range_ofBoundedPowerSeries_iff]; intro h; have h1 := h (-1) (by omega); simp at h1

/-- Over $\mathbb{Q}_p$, $1 + Z \in \mathcal{A}_{\mathbb{Q}_p}$ is a unit. -/
theorem isUnit_one_add_Z_padic : IsUnit (1 + (Z : AmiceRing ℚ_[p])) := by
  rw [isUnit_iff_exists_norm_coeff_eq_norm]
  have hc0 : (1 + (Z : AmiceRing ℚ_[p])).coeff 0 = 1 := by simp
  refine ⟨fun h ↦ by simp [h] at hc0, 0, ?_⟩
  rw [hc0, norm_one]; refine le_antisymm ?_ (norm_le_iff.mpr fun n ↦ ?_)
  · have := norm_coeff_le_norm (1 + (Z : AmiceRing ℚ_[p])) 0
    rwa [hc0, norm_one] at this
  · rw [coeff_add, coeff_one, coeff_Z]
    by_cases h0 : n = 0; · subst h0; simp
    by_cases h1 : n = 1; · subst h1; simp
    simp [h0, h1]

/-- Over $\mathbb{C}_p$, `AmiceRing ℂ_[p]` possesses nonzero non-units: a series
$\sum_{m \ge 1} c_m Z^m$ with $c_m^m = p$ has Gauss norm $1$ while every coefficient satisfies
$\lVert c_m \rVert = p^{-1/m} < 1$. -/
theorem exists_ne_zero_not_isUnit_padicComplex :
    ∃ f : AmiceRing ℂ_[p], f ≠ 0 ∧ ¬ IsUnit f := by
  have hp_prime : p.Prime := Fact.out
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  choose c hc using fun m : ℕ ↦ IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (Nat.succ_pos m)
  have hc_norm (m : ℕ) : ‖c m‖ = ((p : ℝ)⁻¹) ^ (1 / ((m : ℝ) + 1)) := by
    have h1 := congrArg (fun x : ℝ ↦ x ^ (1 / ((m : ℝ) + 1)))
      (show ‖c m‖ ^ (m + 1) = (p : ℝ)⁻¹ by rw [← norm_pow, hc m, hp_norm])
    rwa [← Real.rpow_natCast (‖c m‖), ← Real.rpow_mul (norm_nonneg _),
      Nat.cast_add, Nat.cast_one, mul_one_div_cancel (by positivity), Real.rpow_one] at h1
  have hc_lt_one (m : ℕ) : ‖c m‖ < 1 :=
    (hc_norm m).trans_lt (Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt)
      (by positivity))
  let f : AmiceRing ℂ_[p] :=
    { coeff := fun n ↦ if 1 ≤ n then c (n - 1).toNat else 0
      tendsto_neg_coeff := tendsto_const_nhds.congr' <| by
        filter_upwards with m; simp [show ¬ (1 ≤ -(m : ℤ)) by omega]
      bddAbove_norm_coeff := ⟨1, Set.forall_mem_range.mpr fun n ↦ by
        split_ifs; · exact (hc_lt_one _).le
        · simp⟩ }
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hf1 : f.coeff 1 = c 0 := by simp [f]
    rw [h0, coeff_zero] at hf1
    have hp0 : (p : ℂ_[p]) = 0 := by simpa [← hf1] using (hc 0).symm
    exact (inv_pos.mpr (by positivity : (0 : ℝ) < p)).ne' (hp_norm ▸ by simp [hp0])
  have hf_norm : ‖f‖ = 1 := le_antisymm (norm_le_iff.mpr fun n ↦ by
    change ‖if 1 ≤ n then c (n - 1).toNat else 0‖ ≤ 1
    split_ifs; · exact (hc_lt_one _).le
    · simp) <| by
      have hlim : Tendsto (fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ (1 / ((m : ℝ) + 1))) atTop (𝓝 1) := by
        simpa [Function.comp_def, one_div] using (Real.continuousAt_const_rpow
          (inv_ne_zero (by positivity : (0 : ℝ) < p).ne')).tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine le_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
      rw [← hc_norm m, show c m = f.coeff ((m : ℤ) + 1) by
        change c m = if 1 ≤ (m : ℤ) + 1 then c ((m : ℤ) + 1 - 1).toNat else 0
        simp [show 1 ≤ (m : ℤ) + 1 by omega]]
      exact norm_coeff_le_norm f ((m : ℤ) + 1)
  refine ⟨f, hf_ne, ?_⟩
  rw [isUnit_iff_exists_norm_coeff_eq_norm, not_and_or]; right; push Not
  intro n; rw [hf_norm]; change ‖if 1 ≤ n then c (n - 1).toNat else 0‖ ≠ 1
  split_ifs; · exact (hc_lt_one _).ne
  · simp

end PadicWitnesses

end AmiceRing

end LaurentSeries
