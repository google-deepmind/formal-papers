module

public import PaperLib.Dynamics.LatticeDensity.BanachDensity
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Algebra.ConstMulAction

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Compact Dynamical Furstenberg Correspondence Principle on `ℤ^N`

Hitting-time sets $U_x = \{a \in \mathbb{Z}^N \mid a + x \in U\}$, the Følner property of the
symmetric integer cubes $F_n = [-n, n]^N \subset \mathbb{Z}^N$, the compact $\mathbb{Z}^N$-action
correspondence principle relating upper Banach density to ergodic $\mathbb{Z}^N$-invariant Borel
probability measures, and the binary shift-space realization $2^{\mathbb{Z}^N}$ yielding
Furstenberg's correspondence principle for arbitrary subsets $E \subseteq \mathbb{Z}^N$.

## Main declarations

- `Dynamics.hittingSet`, `Dynamics.hittingSet_def`, `Dynamics.mem_hittingSet_iff`,
  `Dynamics.hittingSet_sub_singleton`, `Dynamics.hittingSet_vadd_eq`,
  `Dynamics.hittingSet_add_singleton`, `Dynamics.iInter_hittingSet_sub_singleton`,
  `Dynamics.iInter_hittingSet_vadd`, `Dynamics.iInter_hittingSet_add_singleton`: hitting-time sets
  and exact translation and finite-intersection identities for $\mathbb{Z}^N$-actions.
- `Dynamics.card_symmDiff_cubeWindow_add_le`, `Dynamics.tendsto_cubeWindow_folner`: quantitative
  and asymptotic Følner property of symmetric integer cubes $F_n = [-n, n]^N$.
- `Dynamics.open_measure_le_upperBanachDensityZN_hittingSet`,
  `Dynamics.iInter_neg_vadd_measure_le_upperBanachDensityZN`,
  `Dynamics.iInter_vadd_measure_le_upperBanachDensityZN`,
  `Dynamics.iInter_vadd_measure_le_upperBanachDensityZN_add_singleton`: dense-orbit lower bounds
  for open sets and their finite shifted intersections in both sign conventions.
- `Dynamics.exists_ergodic_vaddInvariant_measure_eq_upperBanachDensityZN`: existence of an ergodic
  $\mathbb{Z}^N$-invariant Borel probability measure attaining
  `upperBanachDensityZN (hittingSet U x₀)` under the invariant zero-boundary condition
  $\nu(\overline{U}) = \nu(U)$.
- `Dynamics.indicatorBool`, `Dynamics.indicatorBool_def`, `Dynamics.indicatorBool_apply_eq_true`,
  `Dynamics.orbitClosure`, `Dynamics.orbitClosure_def`, `Dynamics.originPoint`,
  `Dynamics.originPoint_def`, `Dynamics.originCylinder`, `Dynamics.originCylinder_def`,
  `Dynamics.isClopen_originCylinder`, `Dynamics.dense_orbit_originPoint`,
  `Dynamics.hittingSet_originCylinder_originPoint`: binary shift-space orbit closure
  $\overline{\mathcal{O}(\mathbf{1}_E)} \subseteq 2^{\mathbb{Z}^N}$ and origin cylinder.
- `Dynamics.furstenberg_correspondence_ZN`: Furstenberg's correspondence principle for arbitrary
  subsets $E \subseteq \mathbb{Z}^N$ in both finite-intersection sign conventions.
- `Dynamics.exists_furstenberg_witness_evenCoordSet`,
  `Dynamics.exists_furstenberg_witness_univ_and_empty`: `[Nontrivial]` separation witnesses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Pointwise Topology symmDiff

namespace Dynamics

section HittingSet

variable {N : ℕ} {X : Type*}

/-- The hitting-time set $U_x = \{a \in \mathbb{Z}^N \mid a +ᵥ x \in U\}$ of a subset
$U \subseteq X$ at a point $x \in X$ under a $\mathbb{Z}^N$-action. -/
def hittingSet [VAdd (Fin N → ℤ) X] (U : Set X) (x : X) : Set (Fin N → ℤ) :=
  {a | a +ᵥ x ∈ U}

lemma hittingSet_def [VAdd (Fin N → ℤ) X] (U : Set X) (x : X) :
    hittingSet (N := N) U x = {a : Fin N → ℤ | a +ᵥ x ∈ U} :=
  rfl

@[simp, grind =]
lemma mem_hittingSet_iff [VAdd (Fin N → ℤ) X] {U : Set X} {x : X} {a : Fin N → ℤ} :
    a ∈ hittingSet (N := N) U x ↔ a +ᵥ x ∈ U :=
  Iff.rfl

@[simp]
lemma hittingSet_empty [VAdd (Fin N → ℤ) X] (x : X) :
    hittingSet (N := N) (∅ : Set X) x = ∅ := by
  ext a; simp

@[simp]
lemma hittingSet_univ [VAdd (Fin N → ℤ) X] (x : X) :
    hittingSet (N := N) (Set.univ : Set X) x = Set.univ := by
  ext a; simp

lemma hittingSet_mono [VAdd (Fin N → ℤ) X] {U V : Set X} (h : U ⊆ V) (x : X) :
    hittingSet (N := N) U x ⊆ hittingSet (N := N) V x :=
  fun _ ha ↦ h ha

lemma hittingSet_iInter [VAdd (Fin N → ℤ) X] {ι : Sort*} (U : ι → Set X) (x : X) :
    hittingSet (N := N) (⋂ i, U i) x = ⋂ i, hittingSet (N := N) (U i) x := by
  ext a; simp

lemma hittingSet_biInter [VAdd (Fin N → ℤ) X] {ι : Type*} (s : Set ι) (U : ι → Set X) (x : X) :
    hittingSet (N := N) (⋂ i ∈ s, U i) x = ⋂ i ∈ s, hittingSet (N := N) (U i) x := by
  ext a; simp

/-- Difference-shift identity for hitting-time sets:
$U_x - \{a\} = ((-a) +ᵥ U)_x$ for every $a \in \mathbb{Z}^N$. -/
theorem hittingSet_sub_singleton [AddAction (Fin N → ℤ) X] (U : Set X) (x : X) (a : Fin N → ℤ) :
    hittingSet (N := N) U x - {a} = hittingSet (N := N) ((-a) +ᵥ U) x := by
  ext b
  simp only [Set.mem_sub, Set.mem_singleton_iff, mem_hittingSet_iff,
    Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_vadd]
  constructor
  · rintro ⟨c, hc, _, rfl, rfl⟩
    convert hc using 2; abel
  · intro hb
    refine ⟨b + a, ?_, a, rfl, by abel⟩
    convert hb using 2; abel

/-- Left-translate identity for hitting-time sets:
$a +ᵥ U_x = (a +ᵥ U)_x$ for every $a \in \mathbb{Z}^N$. -/
theorem hittingSet_vadd_eq [AddAction (Fin N → ℤ) X] (U : Set X) (x : X) (a : Fin N → ℤ) :
    a +ᵥ hittingSet (N := N) U x = hittingSet (N := N) (a +ᵥ U) x := by
  ext b
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, mem_hittingSet_iff, vadd_eq_add, vadd_vadd]

/-- Sum-shift identity for hitting-time sets:
$U_x + \{a\} = (a +ᵥ U)_x$ for every $a \in \mathbb{Z}^N$. -/
theorem hittingSet_add_singleton [AddAction (Fin N → ℤ) X] (U : Set X) (x : X) (a : Fin N → ℤ) :
    hittingSet (N := N) U x + {a} = hittingSet (N := N) (a +ᵥ U) x := by
  ext b
  simp only [Set.mem_add, Set.mem_singleton_iff, mem_hittingSet_iff,
    Set.mem_vadd_set_iff_neg_vadd_mem, vadd_vadd]
  constructor
  · rintro ⟨c, hc, _, rfl, rfl⟩
    convert hc using 2; abel
  · intro hb
    refine ⟨b - a, ?_, a, rfl, by abel⟩
    convert hb using 2; abel

/-- Finite-intersection hitting-time identity in difference-shift form:
$\bigcap_{a \in F} (U_x - \{a\}) = (\bigcap_{a \in F} (-a) +ᵥ U)_x$. -/
theorem iInter_hittingSet_sub_singleton [AddAction (Fin N → ℤ) X] (U : Set X) (x : X)
    (F : Finset (Fin N → ℤ)) :
    (⋂ a ∈ F, (hittingSet (N := N) U x - {a})) =
      hittingSet (N := N) (⋂ a ∈ F, (-a) +ᵥ U) x := by
  ext b
  simp only [Set.mem_iInter, mem_hittingSet_iff]
  exact forall₂_congr fun a _ ↦ by
    rw [hittingSet_sub_singleton, mem_hittingSet_iff]

/-- Finite-intersection hitting-time identity in positive-translate form:
$\bigcap_{a \in F} (a +ᵥ U_x) = (\bigcap_{a \in F} a +ᵥ U)_x$. -/
theorem iInter_hittingSet_vadd [AddAction (Fin N → ℤ) X] (U : Set X) (x : X)
    (F : Finset (Fin N → ℤ)) :
    (⋂ a ∈ F, (a +ᵥ hittingSet (N := N) U x)) =
      hittingSet (N := N) (⋂ a ∈ F, a +ᵥ U) x := by
  ext b
  simp only [Set.mem_iInter, mem_hittingSet_iff]
  exact forall₂_congr fun a _ ↦ by
    rw [hittingSet_vadd_eq, mem_hittingSet_iff]

/-- Finite-intersection hitting-time identity in sum-shift form:
$\bigcap_{a \in F} (U_x + \{a\}) = (\bigcap_{a \in F} a +ᵥ U)_x$. -/
theorem iInter_hittingSet_add_singleton [AddAction (Fin N → ℤ) X] (U : Set X) (x : X)
    (F : Finset (Fin N → ℤ)) :
    (⋂ a ∈ F, (hittingSet (N := N) U x + {a})) =
      hittingSet (N := N) (⋂ a ∈ F, a +ᵥ U) x := by
  ext b
  simp only [Set.mem_iInter, mem_hittingSet_iff]
  exact forall₂_congr fun a _ ↦ by
    rw [hittingSet_add_singleton, mem_hittingSet_iff]

end HittingSet

section FolnerCubes

private lemma card_sdiff_Icc_image_add_le (n : ℕ) (k : ℤ) :
    ((Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + k) \ Finset.Icc (-(n : ℤ)) (n : ℤ)).card ≤
      k.natAbs := by
  classical
  by_cases hk : 0 ≤ k
  · have hsub :
        (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + k) \ Finset.Icc (-(n : ℤ)) (n : ℤ) ⊆
          Finset.Icc ((n : ℤ) + 1) ((n : ℤ) + k) := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_Icc] at hy
      rcases hy with ⟨⟨x, hx, rfl⟩, hnot⟩
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_Icc]
      omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]; omega
  · have hsub :
        (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + k) \ Finset.Icc (-(n : ℤ)) (n : ℤ) ⊆
          Finset.Icc (-(n : ℤ) + k) (-(n : ℤ) - 1) := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_Icc] at hy
      rcases hy with ⟨⟨x, hx, rfl⟩, hnot⟩
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_Icc]
      omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]; omega

private lemma card_sdiff_cubeWindow_image_add_le {N : ℕ} (n : ℕ) (g : Fin N → ℤ) :
    (((cubeWindow N n).image (· + g)) \ cubeWindow N n).card ≤
      (∑ i : Fin N, (g i).natAbs) * (2 * n + 1) ^ (N - 1) := by
  classical
  let slice : Fin N → Finset (Fin N → ℤ) := fun i₀ ↦
    Fintype.piFinset fun i : Fin N ↦
      if i = i₀ then
        (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + g i₀) \ Finset.Icc (-(n : ℤ)) (n : ℤ)
      else (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + g i)
  have hsub : (cubeWindow N n).image (· + g) \ cubeWindow N n ⊆ Finset.univ.biUnion slice := by
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_image] at hy
    rcases hy with ⟨⟨x, hx, rfl⟩, hnot⟩
    rw [mem_cubeWindow_iff] at hx hnot
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs with hi
    · subst hi
      rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_Icc]
      refine ⟨⟨x i, Finset.mem_Icc.mpr (hx i), rfl⟩, fun hmem ↦ ?_⟩
      exact (hi₀ hmem.1).not_ge hmem.2
    · exact Finset.mem_image.mpr ⟨x i, Finset.mem_Icc.mpr (hx i), rfl⟩
  have hslice_card : ∀ i₀ : Fin N, (slice i₀).card ≤ (g i₀).natAbs * (2 * n + 1) ^ (N - 1) := by
    intro i₀
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hIcc : ∀ k : ℤ, ((Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + k)).card = 2 * n + 1 :=
      fun k ↦ by
        rw [Finset.card_image_of_injective _ (add_left_injective k), Int.card_Icc]; omega
    have hrest : ∀ i ∈ Finset.univ.erase i₀,
        (if i = i₀ then
          (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + g i₀) \ Finset.Icc (-(n : ℤ)) (n : ℤ)
        else (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (· + g i)).card = 2 * n + 1 := fun i hi ↦ by
      rw [ite_eq_right (Finset.ne_of_mem_erase hi), hIcc]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (card_sdiff_Icc_image_add_le n (g i₀))
  calc (((cubeWindow N n).image (· + g)) \ cubeWindow N n).card
      ≤ (Finset.univ.biUnion slice).card := Finset.card_le_card hsub
    _ ≤ ∑ i₀ : Fin N, (slice i₀).card := Finset.card_biUnion_le
    _ ≤ ∑ i₀ : Fin N, (g i₀).natAbs * (2 * n + 1) ^ (N - 1) :=
        Finset.sum_le_sum fun i₀ _ ↦ hslice_card i₀
    _ = (∑ i₀ : Fin N, (g i₀).natAbs) * (2 * n + 1) ^ (N - 1) :=
        (Finset.sum_mul _ _ _).symm

/-- Quantitative Følner bound for symmetric integer cube windows $F_n = [-n, n]^N$:
$|(F_n + g) \triangle F_n| \le 2 (\sum_i |g_i|) (2n + 1)^{N - 1}$. -/
theorem card_symmDiff_cubeWindow_add_le {N : ℕ} (n : ℕ) (g : Fin N → ℤ) :
    (((cubeWindow N n).image (· + g)) ∆ (cubeWindow N n)).card ≤
      2 * (∑ i : Fin N, (g i).natAbs) * (2 * n + 1) ^ (N - 1) := by
  classical
  have hcard_right :
      (cubeWindow N n \ (cubeWindow N n).image (· + g)).card =
        ((cubeWindow N n).image (· + (-g)) \ cubeWindow N n).card := by
    refine Finset.card_bij (fun x _ ↦ x + (-g)) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_image] at hx ⊢
      refine ⟨⟨x, hx.1, rfl⟩, fun hmem ↦ hx.2 ⟨x + (-g), hmem, by abel⟩⟩
    · intro y hy
      rw [Finset.mem_sdiff, Finset.mem_image] at hy
      rcases hy with ⟨⟨x, hx, rfl⟩, hnot⟩
      refine ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun hmem ↦ ?_⟩, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨z, hz, hzg⟩
      have hzy : x + (-g) = z := by
        calc x + (-g) = (z + g) + (-g) := by rw [hzg]
          _ = z := by abel
      exact hnot (hzy ▸ hz)
  have hneg_sum : ∑ i : Fin N, ((-g) i).natAbs = ∑ i : Fin N, (g i).natAbs := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hbound : (((cubeWindow N n).image (· + g)) \ cubeWindow N n).card +
      (cubeWindow N n \ (cubeWindow N n).image (· + g)).card ≤
      2 * (∑ i : Fin N, (g i).natAbs) * (2 * n + 1) ^ (N - 1) := by
    rw [hcard_right]
    have h1 := card_sdiff_cubeWindow_image_add_le n g
    have h2 := card_sdiff_cubeWindow_image_add_le n (-g)
    rw [hneg_sum] at h2
    linarith
  calc (((cubeWindow N n).image (· + g)) ∆ (cubeWindow N n)).card
      = (((cubeWindow N n).image (· + g) \ cubeWindow N n) ∪
          (cubeWindow N n \ (cubeWindow N n).image (· + g))).card := rfl
    _ ≤ ((cubeWindow N n).image (· + g) \ cubeWindow N n).card +
          (cubeWindow N n \ (cubeWindow N n).image (· + g)).card := Finset.card_union_le _ _
    _ ≤ 2 * (∑ i : Fin N, (g i).natAbs) * (2 * n + 1) ^ (N - 1) := hbound

/-- Asymptotic Følner property of symmetric integer cube windows $F_n = [-n, n]^N$: for every
shift $g \in \mathbb{Z}^N$, $|(F_n + g) \triangle F_n| / |F_n| \to 0$ as $n \to \infty$. -/
theorem tendsto_cubeWindow_folner {N : ℕ} (g : Fin N → ℤ) :
    Tendsto
      (fun n : ℕ ↦
        ((((cubeWindow N n).image (· + g)) ∆ (cubeWindow N n)).card : ℝ) /
          ((cubeWindow N n).card : ℝ))
      atTop (𝓝 0) := by
  classical
  rcases eq_or_ne N 0 with rfl | hN
  · have hg : g = 0 := funext fun i ↦ Fin.elim0 i
    subst hg
    have hzero : ∀ n : ℕ,
        ((((cubeWindow 0 n).image (· + 0)) ∆ (cubeWindow 0 n)).card : ℝ) /
          ((cubeWindow 0 n).card : ℝ) = 0 := fun n ↦ by
      have himg : (cubeWindow 0 n).image (· + (0 : Fin 0 → ℤ)) = cubeWindow 0 n := by
        ext x
        simp only [Finset.mem_image, add_zero, exists_eq_right]
      rw [himg, symmDiff_self]
      change ((∅ : Finset (Fin 0 → ℤ)).card : ℝ) / ((cubeWindow 0 n).card : ℝ) = 0
      simp
    simp only [hzero]
    exact tendsto_const_nhds
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let C : ℝ := 2 * ((∑ i : Fin N, (g i).natAbs : ℕ) : ℝ)
    have hC0 : 0 ≤ C := by positivity
    have hlimC : Tendsto (fun n : ℕ ↦ C / ((2 * n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1))
      dsimp only [Function.comp_def]
      refine div_le_div_of_nonneg_left hC0 (by positivity) ?_
      exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hlimC
    rw [card_cubeWindow]
    have hpow_split : (2 * n + 1) ^ N = (2 * n + 1) * (2 * n + 1) ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hNpos, pow_succ']
    have hpos_pow : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ (N - 1) := by positivity
    calc ((((cubeWindow N n).image (· + g)) ∆ (cubeWindow N n)).card : ℝ) /
            (((2 * n + 1) ^ N : ℕ) : ℝ)
        ≤ ((2 * (∑ i : Fin N, (g i).natAbs) * (2 * n + 1) ^ (N - 1) : ℕ) : ℝ) /
            (((2 * n + 1) * (2 * n + 1) ^ (N - 1) : ℕ) : ℝ) := by
          rw [← hpow_split]
          exact div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (card_symmDiff_cubeWindow_add_le n g)) (by positivity)
      _ = C / ((2 * n + 1 : ℕ) : ℝ) := by
          simp only [C]; push_cast
          exact mul_div_mul_right _ _ hpos_pow.ne'

end FolnerCubes

section CompactActionCorrespondence

variable {N : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [AddAction (Fin N → ℤ) X] [ContinuousConstVAdd (Fin N → ℤ) X]

omit [AddAction (Fin N → ℤ) X] [ContinuousConstVAdd (Fin N → ℤ) X] in
private lemma regular_of_compact_t2_secondCountable (ν : Measure X) [IsFiniteMeasure ν] :
    ν.Regular := by
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν

omit [T2Space X] [SecondCountableTopology X] [AddAction (Fin N → ℤ) X]
  [ContinuousConstVAdd (Fin N → ℤ) X] in
private lemma integrable_continuousMap_compact {ν : Measure X} [IsFiniteMeasure ν]
    (f : C(X, ℝ)) : Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace f)

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
private lemma integral_vadd_eq {ν : Measure X} [VAddInvariantMeasure (Fin N → ℤ) X ν]
    (b : Fin N → ℤ) (f : C(X, ℝ)) : ∫ x, f (b +ᵥ x) ∂ν = ∫ x, f x ∂ν := by
  have hmp : MeasurePreserving (b +ᵥ ·) ν ν :=
    ⟨(continuous_const_vadd b).measurable, by
      ext s hs
      rw [Measure.map_apply (continuous_const_vadd b).measurable hs]
      exact VAddInvariantMeasure.measure_preimage_vadd b hs⟩
  calc ∫ x, f (b +ᵥ x) ∂ν
      = ∫ y, f y ∂(ν.map (b +ᵥ ·)) :=
        (integral_map hmp.measurable.aemeasurable f.continuous.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂ν := by rw [hmp.map_eq]

private lemma continuousMap_integral_le_upperBanachDensityZN_hittingSet
    {W : Set X} {x₀ : X} (hdense : Dense (Set.range fun a : Fin N → ℤ ↦ a +ᵥ x₀))
    {ν : Measure X} [VAddInvariantMeasure (Fin N → ℤ) X ν] [IsProbabilityMeasure ν]
    (f : C(X, ℝ)) (hf1 : ∀ x, f x ≤ 1) (hfW : ∀ x, x ∉ W → f x = 0) :
    ∫ x, f x ∂ν ≤ upperBanachDensityZN (hittingSet (N := N) W x₀) := by
  have hstep : ∀ n : ℕ, ∃ a : Fin N → ℤ,
      ∫ x, f x ∂ν - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        cubeDensity (hittingSet (N := N) W x₀) n a := by
    intro n
    let avg : X → ℝ := fun x ↦
      (∑ b ∈ cubeWindow N n, f (b +ᵥ x)) / ((cubeWindow N n).card : ℝ)
    have havg_cont : Continuous avg := by
      dsimp only [avg]
      fun_prop
    have havg_int : Integrable avg ν :=
      havg_cont.integrable_of_hasCompactSupport (.of_compactSpace avg)
    have havg_eq : ∫ x, avg x ∂ν = ∫ x, f x ∂ν := by
      simp only [avg, integral_div]
      rw [integral_finsetSum (cubeWindow N n) (f := fun b x ↦ f (b +ᵥ x)) fun b _ ↦
        (f.continuous.comp (continuous_const_vadd b)).integrable_of_hasCompactSupport
          (.of_compactSpace _)]
      have hsum : ∑ b ∈ cubeWindow N n, ∫ x, f (b +ᵥ x) ∂ν =
          ((cubeWindow N n).card : ℝ) * ∫ x, f x ∂ν := by
        rw [Finset.sum_congr rfl fun b _ ↦ integral_vadd_eq b f, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, mul_div_cancel_left₀ _ (card_cubeWindow_pos_real N n).ne']
    obtain ⟨y, hy⟩ := exists_integral_le havg_int
    rw [havg_eq] at hy
    have hopen : IsOpen {x : X | ∫ z, f z ∂ν - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < avg x} :=
      isOpen_lt continuous_const havg_cont
    have hy_mem : y ∈ {x : X | ∫ z, f z ∂ν - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < avg x} := by
      have hpos : (0 : ℝ) < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
      rw [Set.mem_ofPred_eq]; linarith
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hdense.exists_mem_open hopen ⟨y, hy_mem⟩
    refine ⟨a, le_trans (le_of_lt ha) ?_⟩
    classical
    rw [cubeDensity_def]
    refine div_le_div_of_nonneg_right ?_ (card_cubeWindow_pos_real N n).le
    calc ∑ b ∈ cubeWindow N n, f (b +ᵥ (a +ᵥ x₀))
        = ∑ b ∈ cubeWindow N n, f ((b + a) +ᵥ x₀) := by
          refine Finset.sum_congr rfl fun b _ ↦ by rw [vadd_vadd]
      _ ≤ ∑ b ∈ cubeWindow N n,
            (if b + a ∈ hittingSet (N := N) W x₀ then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          split_ifs with hb
          · exact hf1 _
          · rw [mem_hittingSet_iff] at hb
            rw [hfW _ hb]
      _ = (((cubeWindow N n).filter (fun b ↦ b + a ∈ hittingSet (N := N) W x₀)).card : ℝ) := by
          rw [Finset.sum_boole]
  choose a ha using hstep
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x, f x ∂ν - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (∫ x, f x ∂ν)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [sub_zero] using (tendsto_const_nhds (x := ∫ x, f x ∂ν)).sub hinv
  calc ∫ x, f x ∂ν
      = limsup (fun n : ℕ ↦ ∫ x, f x ∂ν - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop :=
        hlim.limsup_eq.symm
    _ ≤ seqUpperDensity (hittingSet (N := N) W x₀) a := by
        rw [seqUpperDensity_def]
        exact limsup_le_limsup (Eventually.of_forall ha) hlim.isCoboundedUnder_le
          (isBoundedUnder_cubeDensity _ _)
    _ ≤ upperBanachDensityZN (hittingSet (N := N) W x₀) :=
        seqUpperDensity_le_upperBanachDensityZN _ _

/-- **Dense-orbit single-open-set lower bound**: on a compact second-countable Hausdorff Borel
$\mathbb{Z}^N$-space $X$, if $x_0 \in X$ has a dense $\mathbb{Z}^N$-orbit, then every open set
$W \subseteq X$ and every $\mathbb{Z}^N$-invariant Borel probability measure $\nu$ satisfy
$\nu(W) \le d^*(W_{x_0})$. -/
theorem open_measure_le_upperBanachDensityZN_hittingSet {W : Set X} (hW : IsOpen W)
    {x₀ : X} (hdense : Dense (Set.range fun a : Fin N → ℤ ↦ a +ᵥ x₀))
    (ν : Measure X) [VAddInvariantMeasure (Fin N → ℤ) X ν] [IsProbabilityMeasure ν] :
    ν.real W ≤ upperBanachDensityZN (hittingSet (N := N) W x₀) := by
  have hreg : ν.Regular := regular_of_compact_t2_secondCountable ν
  have hENN : ν W ≤ ENNReal.ofReal (upperBanachDensityZN (hittingSet (N := N) W x₀)) := by
    rw [hW.measure_eq_biSup_integral_continuous ν]
    refine iSup_le fun f ↦ iSup_le fun hf_cont ↦ iSup_le fun hfW ↦ iSup_le fun _ ↦
      iSup_le fun hf1 ↦ ENNReal.ofReal_le_ofReal ?_
    exact continuousMap_integral_le_upperBanachDensityZN_hittingSet hdense ⟨f, hf_cont⟩
      hf1 (fun x hx ↦ hfW hx)
  rw [Measure.real, ← ENNReal.toReal_ofReal (upperBanachDensityZN_nonneg _)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN

/-- **Dense-orbit finite-intersection lower bound (difference-shift sign)**: if $U \subseteq X$ is
open, $x_0$ has dense $\mathbb{Z}^N$-orbit, and $\nu$ is a $\mathbb{Z}^N$-invariant Borel
probability measure, then for every finite set $F \subset \mathbb{Z}^N$,
$\nu(\bigcap_{a \in F} (-a) +ᵥ U) \le d^*(\bigcap_{a \in F} (U_{x_0} - \{a\}))$. -/
theorem iInter_neg_vadd_measure_le_upperBanachDensityZN {U : Set X} (hU : IsOpen U)
    {x₀ : X} (hdense : Dense (Set.range fun a : Fin N → ℤ ↦ a +ᵥ x₀))
    (F : Finset (Fin N → ℤ))
    (ν : Measure X) [VAddInvariantMeasure (Fin N → ℤ) X ν] [IsProbabilityMeasure ν] :
    ν.real (⋂ a ∈ F, (-a) +ᵥ U) ≤
      upperBanachDensityZN (⋂ a ∈ F, (hittingSet (N := N) U x₀ - {a})) := by
  rw [iInter_hittingSet_sub_singleton]
  have hopen : IsOpen (⋂ a ∈ F, (-a) +ᵥ U) :=
    F.finite_toSet.isOpen_biInter fun a _ ↦ hU.vadd (-a)
  exact open_measure_le_upperBanachDensityZN_hittingSet hopen hdense ν

/-- **Dense-orbit finite-intersection lower bound (positive-translate sign)**: if $U \subseteq X$ is
open, $x_0$ has dense $\mathbb{Z}^N$-orbit, and $\nu$ is a $\mathbb{Z}^N$-invariant Borel
probability measure, then for every finite set $F \subset \mathbb{Z}^N$,
$\nu(\bigcap_{a \in F} a +ᵥ U) \le d^*(\bigcap_{a \in F} (a +ᵥ U_{x_0}))$. -/
theorem iInter_vadd_measure_le_upperBanachDensityZN {U : Set X} (hU : IsOpen U)
    {x₀ : X} (hdense : Dense (Set.range fun a : Fin N → ℤ ↦ a +ᵥ x₀))
    (F : Finset (Fin N → ℤ))
    (ν : Measure X) [VAddInvariantMeasure (Fin N → ℤ) X ν] [IsProbabilityMeasure ν] :
    ν.real (⋂ a ∈ F, a +ᵥ U) ≤
      upperBanachDensityZN (⋂ a ∈ F, (a +ᵥ hittingSet (N := N) U x₀)) := by
  rw [iInter_hittingSet_vadd]
  have hopen : IsOpen (⋂ a ∈ F, a +ᵥ U) :=
    F.finite_toSet.isOpen_biInter fun a _ ↦ hU.vadd a
  exact open_measure_le_upperBanachDensityZN_hittingSet hopen hdense ν

/-- **Dense-orbit finite-intersection lower bound (sum-shift sign)**: if $U \subseteq X$ is open,
$x_0$ has dense $\mathbb{Z}^N$-orbit, and $\nu$ is a $\mathbb{Z}^N$-invariant Borel probability
measure, then for every finite set $F \subset \mathbb{Z}^N$,
$\nu(\bigcap_{a \in F} a +ᵥ U) \le d^*(\bigcap_{a \in F} (U_{x_0} + \{a\}))$. -/
theorem iInter_vadd_measure_le_upperBanachDensityZN_add_singleton {U : Set X} (hU : IsOpen U)
    {x₀ : X} (hdense : Dense (Set.range fun a : Fin N → ℤ ↦ a +ᵥ x₀))
    (F : Finset (Fin N → ℤ))
    (ν : Measure X) [VAddInvariantMeasure (Fin N → ℤ) X ν] [IsProbabilityMeasure ν] :
    ν.real (⋂ a ∈ F, a +ᵥ U) ≤
      upperBanachDensityZN (⋂ a ∈ F, (hittingSet (N := N) U x₀ + {a})) := by
  rw [iInter_hittingSet_add_singleton]
  have hopen : IsOpen (⋂ a ∈ F, a +ᵥ U) :=
    F.finite_toSet.isOpen_biInter fun a _ ↦ hU.vadd a
  exact open_measure_le_upperBanachDensityZN_hittingSet hopen hdense ν

private noncomputable def translateContinuousMap (g : Fin N → ℤ) (f : C(X, ℝ)) : C(X, ℝ) where
  toFun x := f (g +ᵥ x)
  continuous_toFun := f.continuous.comp (continuous_const_vadd g)

private def weakDualStateSet : Set (WeakDual ℝ C(X, ℝ)) :=
  {ψ : WeakDual ℝ C(X, ℝ) | ψ 1 = 1 ∧ ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ ψ f}

private def weakDualInvStateSet : Set (WeakDual ℝ C(X, ℝ)) :=
  {ψ ∈ weakDualStateSet (X := X) | ∀ (g : Fin N → ℤ) (f : C(X, ℝ)),
    ψ (translateContinuousMap g f) = ψ f}

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [AddAction (Fin N → ℤ) X] [ContinuousConstVAdd (Fin N → ℤ) X] in
private lemma abs_apply_le_mul_norm_continuousMap (L : C(X, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ L f) (g : C(X, ℝ)) :
    |L g| ≤ L 1 * ‖g‖ := by
  have hle1 : g ≤ ‖g‖ • (1 : C(X, ℝ)) := fun x ↦ by
    simpa [Real.norm_eq_abs] using (le_abs_self (g x)).trans (g.norm_coe_le_norm x)
  have hle2 : -(‖g‖ • (1 : C(X, ℝ))) ≤ g := fun x ↦ by
    simpa [Real.norm_eq_abs] using (neg_le_of_abs_le (g.norm_coe_le_norm x))
  have h1 : 0 ≤ L (‖g‖ • (1 : C(X, ℝ)) - g) := hpos _ (fun x ↦ sub_nonneg.mpr (hle1 x))
  have h2 : 0 ≤ L (g + ‖g‖ • (1 : C(X, ℝ))) := hpos _ (fun x ↦ by
    simpa [neg_le_iff_add_nonneg] using hle2 x)
  rw [map_sub, map_smul, smul_eq_mul] at h1
  rw [map_add, map_smul, smul_eq_mul] at h2
  rw [abs_le]
  constructor <;> linarith

private noncomputable def posLinearToWeakDual (L : C(X, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ L f) : WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual (L.mkContinuous ‖L 1‖ fun g ↦ by
    have habs := abs_apply_le_mul_norm_continuousMap L hpos g
    simpa [Real.norm_eq_abs] using habs.trans
      (mul_le_mul_of_nonneg_right (le_abs_self (L 1)) (norm_nonneg g)))

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [AddAction (Fin N → ℤ) X] [ContinuousConstVAdd (Fin N → ℤ) X] in
private lemma isCompact_weakDualStateSet : IsCompact (weakDualStateSet (X := X)) := by
  have hsub : weakDualStateSet (X := X) ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1 := by
    rintro ψ ⟨hψ1, hψpos⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right (WeakDual.toStrongDual ψ)]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
    have habs := abs_apply_le_mul_norm_continuousMap (WeakDual.toStrongDual ψ).toLinearMap hψpos g
    have h1 : (WeakDual.toStrongDual ψ).toLinearMap 1 = 1 := hψ1
    simpa [Real.norm_eq_abs, h1] using habs
  have hclosed : IsClosed (weakDualStateSet (X := X)) := by
    have hc1 : IsClosed {ψ : WeakDual ℝ C(X, ℝ) | ψ 1 = 1} :=
      isClosed_eq (WeakDual.continuous_eval continuous_id 1) continuous_const
    have hc2 : IsClosed {ψ : WeakDual ℝ C(X, ℝ) | ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ ψ g} := by
      have h2 : {ψ : WeakDual ℝ C(X, ℝ) | ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ ψ g} =
          ⋂ g : C(X, ℝ), ⋂ (_ : 0 ≤ g), {ψ : WeakDual ℝ C(X, ℝ) | 0 ≤ ψ g} := by
        ext ψ; simp
      rw [h2]
      exact isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (WeakDual.continuous_eval continuous_id g)
    exact hc1.inter hc2
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).of_isClosed_subset
    hclosed hsub

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private lemma isClosed_weakDualInvStateSet :
    IsClosed (weakDualInvStateSet (N := N) (X := X)) := by
  have hc1 : IsClosed (weakDualStateSet (X := X)) := isCompact_weakDualStateSet.isClosed
  have hc2 : IsClosed {ψ : WeakDual ℝ C(X, ℝ) |
      ∀ (g : Fin N → ℤ) (f : C(X, ℝ)), ψ (translateContinuousMap g f) = ψ f} := by
    have h2 : {ψ : WeakDual ℝ C(X, ℝ) |
        ∀ (g : Fin N → ℤ) (f : C(X, ℝ)), ψ (translateContinuousMap g f) = ψ f} =
        ⋂ g : Fin N → ℤ, ⋂ f : C(X, ℝ),
          {ψ : WeakDual ℝ C(X, ℝ) | ψ (translateContinuousMap g f) = ψ f} := by
      ext ψ; simp
    rw [h2]
    exact isClosed_iInter fun g ↦ isClosed_iInter fun f ↦
      isClosed_eq (WeakDual.continuous_eval continuous_id (translateContinuousMap g f))
        (WeakDual.continuous_eval continuous_id f)
  exact hc1.inter hc2

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private lemma isCompact_weakDualInvStateSet :
    IsCompact (weakDualInvStateSet (N := N) (X := X)) :=
  isCompact_weakDualStateSet.of_isClosed_subset isClosed_weakDualInvStateSet fun _ h ↦ h.1

omit [AddAction (Fin N → ℤ) X] [ContinuousConstVAdd (Fin N → ℤ) X] in
private lemma measure_eq_of_forall_integral_eq {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ f : C(X, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  have : μ.Regular := regular_of_compact_t2_secondCountable μ
  have : ν.Regular := regular_of_compact_t2_secondCountable ν
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ h f.toContinuousMap

private lemma existsUnique_measure_of_weakDualInvState {ψ : WeakDual ℝ C(X, ℝ)}
    (hψ : ψ ∈ weakDualInvStateSet (N := N) (X := X)) :
    ∃! ν : Measure X, VAddInvariantMeasure (Fin N → ℤ) X ν ∧ IsProbabilityMeasure ν ∧
      ∀ f : C(X, ℝ), ∫ x, f x ∂ν = ψ f := by
  rcases hψ with ⟨⟨hψ1, hψpos⟩, hψinv⟩
  let L : C(X, ℝ) →ₗ[ℝ] ℝ := (WeakDual.toStrongDual ψ).toLinearMap
  obtain ⟨ν, hprob, hreg, hν⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by simpa [L] using hψ1 ▸ zero_lt_one)
      (fun f hf ↦ hψpos f hf)
  have hν_eq : ∀ f : C(X, ℝ), ∫ x, f x ∂ν = ψ f := fun f ↦ by
    have h1 : L 1 = 1 := hψ1
    simpa [L, h1] using hν f
  have hinv : VAddInvariantMeasure (Fin N → ℤ) X ν := by
    refine ⟨fun g s hs ↦ ?_⟩
    have hmap : ν.map (g +ᵥ ·) = ν := by
      have : IsFiniteMeasure (ν.map (g +ᵥ ·)) :=
        Measure.isFiniteMeasure_map ν (g +ᵥ ·)
      refine measure_eq_of_forall_integral_eq fun f ↦ ?_
      calc ∫ x, f x ∂(ν.map (g +ᵥ ·))
          = ∫ x, f (g +ᵥ x) ∂ν :=
            integral_map (continuous_const_vadd g).aemeasurable
              f.continuous.aestronglyMeasurable
        _ = ∫ x, translateContinuousMap g f x ∂ν := rfl
        _ = ψ (translateContinuousMap g f) := hν_eq _
        _ = ψ f := hψinv g f
        _ = ∫ x, f x ∂ν := (hν_eq f).symm
    rw [← Measure.map_apply (continuous_const_vadd g).measurable hs, hmap]
  refine ⟨ν, ⟨hinv, hprob, hν_eq⟩, ?_⟩
  rintro μ ⟨-, hμprob, hμ_eq⟩
  exact measure_eq_of_forall_integral_eq fun f ↦ (hμ_eq f).trans (hν_eq f).symm

private noncomputable def measureToWeakDual (ν : Measure X) [IsFiniteMeasure ν] :
    WeakDual ℝ C(X, ℝ) :=
  posLinearToWeakDual
    { toFun := fun f ↦ ∫ x, f x ∂ν
      map_add' := fun f g ↦
        integral_add (integrable_continuousMap_compact f) (integrable_continuousMap_compact g)
      map_smul' := fun c f ↦ integral_smul c f }
    (fun _ hf ↦ integral_nonneg fun x ↦ hf x)

omit [T2Space X] [SecondCountableTopology X] in
private lemma measureToWeakDual_apply (ν : Measure X) [IsFiniteMeasure ν] (f : C(X, ℝ)) :
    measureToWeakDual ν f = ∫ x, f x ∂ν :=
  rfl

omit [T2Space X] [SecondCountableTopology X] in
private lemma measureToWeakDual_mem_weakDualInvStateSet (ν : Measure X)
    [VAddInvariantMeasure (Fin N → ℤ) X ν] [IsProbabilityMeasure ν] :
    measureToWeakDual ν ∈ weakDualInvStateSet (N := N) (X := X) := by
  refine ⟨⟨?_, fun f hf ↦ integral_nonneg fun x ↦ hf x⟩, fun g f ↦ ?_⟩
  · change ∫ _ : X, (1 : ℝ) ∂ν = 1
    simp
  · exact integral_vadd_eq g f

private noncomputable def empiricalCubeState (x₀ : X) (n : ℕ) (a : Fin N → ℤ) :
    WeakDual ℝ C(X, ℝ) :=
  posLinearToWeakDual
    { toFun := fun f ↦
        (∑ b ∈ cubeWindow N n, f ((b + a) +ᵥ x₀)) / ((cubeWindow N n).card : ℝ)
      map_add' := fun f g ↦ by
        simp [Finset.sum_add_distrib, add_div]
      map_smul' := fun c f ↦ by
        simp [← Finset.mul_sum, mul_div_assoc] }
    (fun _ hf ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ hf _) (card_cubeWindow_pos_real N n).le)

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ContinuousConstVAdd (Fin N → ℤ) X] in
private lemma empiricalCubeState_apply (x₀ : X) (n : ℕ) (a : Fin N → ℤ) (f : C(X, ℝ)) :
    empiricalCubeState x₀ n a f =
      (∑ b ∈ cubeWindow N n, f ((b + a) +ᵥ x₀)) / ((cubeWindow N n).card : ℝ) :=
  rfl

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ContinuousConstVAdd (Fin N → ℤ) X] in
private lemma empiricalCubeState_mem_weakDualStateSet (x₀ : X) (n : ℕ) (a : Fin N → ℤ) :
    empiricalCubeState x₀ n a ∈ weakDualStateSet (X := X) := by
  refine ⟨?_, fun f hf ↦ ?_⟩
  · rw [empiricalCubeState_apply]
    simp only [one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_self (card_cubeWindow_pos_real N n).ne'
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ hf _) (card_cubeWindow_pos_real N n).le

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private lemma abs_empiricalCubeState_translate_sub_le (x₀ : X) (n : ℕ) (a g : Fin N → ℤ)
    (f : C(X, ℝ)) :
    |empiricalCubeState x₀ n a (translateContinuousMap g f) - empiricalCubeState x₀ n a f| ≤
      ‖f‖ * ((((cubeWindow N n).image (· + g)) ∆ (cubeWindow N n)).card : ℝ) /
        ((cubeWindow N n).card : ℝ) := by
  classical
  let φ : (Fin N → ℤ) → ℝ := fun c ↦ f ((c + a) +ᵥ x₀)
  have hphi_bound : ∀ c, |φ c| ≤ ‖f‖ := fun c ↦ by
    simpa [φ, Real.norm_eq_abs] using f.norm_coe_le_norm ((c + a) +ᵥ x₀)
  have hshift : ∑ b ∈ cubeWindow N n, f (g +ᵥ ((b + a) +ᵥ x₀)) =
      ∑ c ∈ (cubeWindow N n).image (· + g), φ c := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [φ]
    rw [vadd_vadd]
    congr 1; abel_nf
  let A := (cubeWindow N n).image (· + g)
  let B := cubeWindow N n
  have hsplitA : ∑ c ∈ A, φ c = (∑ c ∈ A \ B, φ c) + (∑ c ∈ A ∩ B, φ c) := by
    have hdisj : Disjoint (A \ B) (A ∩ B) :=
      Finset.disjoint_left.mpr fun c hc1 hc2 ↦
        (Finset.mem_sdiff.mp hc1).2 (Finset.mem_inter.mp hc2).2
    rw [← Finset.sum_union hdisj, Finset.sdiff_union_inter]
  have hsplitB : ∑ c ∈ B, φ c = (∑ c ∈ B \ A, φ c) + (∑ c ∈ A ∩ B, φ c) := by
    have hdisj : Disjoint (B \ A) (B ∩ A) :=
      Finset.disjoint_left.mpr fun c hc1 hc2 ↦
        (Finset.mem_sdiff.mp hc1).2 (Finset.mem_inter.mp hc2).2
    rw [Finset.inter_comm A B, ← Finset.sum_union hdisj, Finset.sdiff_union_inter]
  have hdiff_sum : (∑ c ∈ A, φ c) - (∑ c ∈ B, φ c) =
      (∑ c ∈ A \ B, φ c) - (∑ c ∈ B \ A, φ c) := by
    rw [hsplitA, hsplitB]; ring
  have habs_diff : |(∑ c ∈ A, φ c) - (∑ c ∈ B, φ c)| ≤ ‖f‖ * ((A ∆ B).card : ℝ) := by
    rw [hdiff_sum]
    have hdisj : Disjoint (A \ B) (B \ A) :=
      Finset.disjoint_left.mpr fun c hc1 hc2 ↦
        (Finset.mem_sdiff.mp hc1).2 (Finset.mem_sdiff.mp hc2).1
    have hcard_sd : ((A ∆ B).card : ℝ) = ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := by
      change (((A \ B) ∪ (B \ A)).card : ℝ) = _
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    calc |(∑ c ∈ A \ B, φ c) - (∑ c ∈ B \ A, φ c)|
        ≤ |∑ c ∈ A \ B, φ c| + |∑ c ∈ B \ A, φ c| := abs_sub _ _
      _ ≤ (∑ c ∈ A \ B, |φ c|) + (∑ c ∈ B \ A, |φ c|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ _ ∈ A \ B, ‖f‖) + (∑ _ ∈ B \ A, ‖f‖) :=
          add_le_add (Finset.sum_le_sum fun c _ ↦ hphi_bound c)
            (Finset.sum_le_sum fun c _ ↦ hphi_bound c)
      _ = ‖f‖ * ((A ∆ B).card : ℝ) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_sd]; ring
  rw [empiricalCubeState_apply, empiricalCubeState_apply, ← sub_div, abs_div,
    abs_of_pos (card_cubeWindow_pos_real N n)]
  change |(∑ b ∈ B, f (g +ᵥ ((b + a) +ᵥ x₀))) - (∑ c ∈ B, φ c)| / (B.card : ℝ) ≤ _
  rw [hshift]
  exact div_le_div_of_nonneg_right habs_diff (card_cubeWindow_pos_real N n).le

private lemma eq_of_mapClusterPt_and_tendsto {α : Type*} {f : α → ℝ} {l : Filter α}
    {x y : ℝ} (hcl : MapClusterPt x l f) (ht : Tendsto f l (𝓝 y)) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have h1 : ∀ᶠ a in l, f a ∈ Metric.ball y (|x - y| / 2) :=
    ht (Metric.ball_mem_nhds y hpos)
  have h2 : ∃ᶠ a in l, f a ∈ Metric.ball x (|x - y| / 2) :=
    mapClusterPt_iff_frequently.mp hcl _ (Metric.ball_mem_nhds x hpos)
  obtain ⟨a, ha1, ha2⟩ := (h2.and_eventually h1).exists
  rw [Metric.mem_ball, Real.dist_eq] at ha1 ha2
  have htri : |x - y| ≤ |f a - x| + |f a - y| := by
    calc |x - y| = |(f a - y) - (f a - x)| := by congr 1; ring
      _ ≤ |f a - y| + |f a - x| := abs_sub _ _
      _ = |f a - x| + |f a - y| := add_comm _ _
  linarith

private lemma exists_vaddInvariant_measure_closure_ge (U : Set X) (x₀ : X) :
    ∃ ν : Measure X, VAddInvariantMeasure (Fin N → ℤ) X ν ∧ IsProbabilityMeasure ν ∧
      upperBanachDensityZN (hittingSet (N := N) U x₀) ≤ ν.real (closure U) := by
  set d : ℝ := upperBanachDensityZN (hittingSet (N := N) U x₀)
  have hd0 : 0 ≤ d := upperBanachDensityZN_nonneg _
  have hpick : ∀ k : ℕ, ∃ (n : ℕ) (a : Fin N → ℤ),
      k ≤ n ∧ d - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        cubeDensity (hittingSet (N := N) U x₀) n a := by
    intro k
    have hpos : (0 : ℝ) < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
    have hhalf_pos : (0 : ℝ) < (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) := by positivity
    have hhalf_lt : (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hlt : d - (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) < d := by linarith
    obtain ⟨r, ⟨a, rfl⟩, hr⟩ :=
      exists_lt_of_lt_csSup (nonempty_seqUpperDensity_range (hittingSet (N := N) U x₀)) hlt
    rw [seqUpperDensity_def] at hr
    have hfreq := Filter.frequently_lt_of_lt_limsup
      (isCoboundedUnder_cubeDensity (hittingSet (N := N) U x₀) a) hr
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨n, hnk, hn⟩ := hfreq k
    exact ⟨n, a n, hnk, by linarith⟩
  choose n a hnk hdens using hpick
  let μ : ℕ → WeakDual ℝ C(X, ℝ) := fun k ↦ empiricalCubeState x₀ (n k) (a k)
  obtain ⟨ψ, hψ_state, hψ_cl⟩ :=
    isCompact_weakDualStateSet.exists_mapClusterPt (f := atTop) (u := μ)
      (Filter.tendsto_principal.mpr (Eventually.of_forall fun k ↦
        empiricalCubeState_mem_weakDualStateSet x₀ (n k) (a k)))
  have hψ_inv : ψ ∈ weakDualInvStateSet (N := N) (X := X) := by
    refine ⟨hψ_state, fun g f ↦ ?_⟩
    let Φ : WeakDual ℝ C(X, ℝ) → ℝ := fun φ ↦ φ (translateContinuousMap g f) - φ f
    have hΦ_cont : Continuous Φ :=
      (WeakDual.continuous_eval continuous_id (translateContinuousMap g f)).sub
        (WeakDual.continuous_eval continuous_id f)
    have hcl_val : MapClusterPt (Φ ψ) atTop (Φ ∘ μ) :=
      hψ_cl.continuousAt_comp hΦ_cont.continuousAt
    have hlim_zero : Tendsto (Φ ∘ μ) atTop (𝓝 0) := by
      have hn_top : Tendsto n atTop atTop :=
        tendsto_atTop_mono hnk tendsto_id
      have hfol := (tendsto_cubeWindow_folner g).comp hn_top
      have hmul : Tendsto
          (fun k ↦ ‖f‖ * ((((cubeWindow N (n k)).image (· + g)) ∆
            (cubeWindow N (n k))).card : ℝ) / ((cubeWindow N (n k)).card : ℝ))
          atTop (𝓝 0) := by
        simpa [mul_div_assoc] using hfol.const_mul ‖f‖
      rw [Metric.tendsto_atTop] at hmul ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := hmul ε hε
      refine ⟨K, fun k hk ↦ ?_⟩
      have hle := abs_empiricalCubeState_translate_sub_le x₀ (n k) (a k) g f
      have hbound := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbound
      rw [Real.dist_eq, sub_zero]
      exact hle.trans_lt hbound
    exact sub_eq_zero.mp (eq_of_mapClusterPt_and_tendsto hcl_val hlim_zero)
  obtain ⟨ν, ⟨hinv, hprob, hν_eq⟩, -⟩ := existsUnique_measure_of_weakDualInvState hψ_inv
  refine ⟨ν, hinv, hprob, ?_⟩
  have hreg : ν.Regular := regular_of_compact_t2_secondCountable ν
  have hENN : ENNReal.ofReal d ≤ ν (closure U) := by
    rw [isClosed_closure.isCompact.measure_eq_biInf_integral_hasCompactSupport ν]
    refine le_iInf fun f ↦ le_iInf fun hf_cont ↦ le_iInf fun _ ↦ le_iInf fun hf1 ↦
      le_iInf fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
    let fC : C(X, ℝ) := ⟨f, hf_cont⟩
    have hψ_f : ∫ x, f x ∂ν = ψ fC := hν_eq fC
    rw [hψ_f]
    have hcl_f : MapClusterPt (ψ fC) atTop (fun k ↦ μ k fC) :=
      hψ_cl.continuousAt_comp (WeakDual.continuous_eval continuous_id fC).continuousAt
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hge : ∀ k : ℕ, d - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ μ k fC := fun k ↦ by
      refine (hdens k).trans ?_
      classical
      rw [cubeDensity_def, empiricalCubeState_apply]
      refine div_le_div_of_nonneg_right ?_ (card_cubeWindow_pos_real N (n k)).le
      calc (((cubeWindow N (n k)).filter (fun b ↦ b + a k ∈ hittingSet (N := N) U x₀)).card : ℝ)
          = ∑ b ∈ cubeWindow N (n k),
              (if b + a k ∈ hittingSet (N := N) U x₀ then (1 : ℝ) else 0) := by
            rw [Finset.sum_boole]
        _ ≤ ∑ b ∈ cubeWindow N (n k), fC ((b + a k) +ᵥ x₀) := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            split_ifs with hb
            · rw [mem_hittingSet_iff] at hb
              exact (hf1 (subset_closure hb)).ge
            · exact hf0 _
    have hfreq := mapClusterPt_iff_frequently.mp hcl_f _
      (Metric.ball_mem_nhds (ψ fC) (half_pos hε))
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    obtain ⟨k, hkK, hk_ball⟩ := hfreq K
    rw [Metric.mem_ball, Real.dist_eq] at hk_ball
    have hk_inv : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < ε / 2 := by
      have hk1 : 2 / ε < ((k + 1 : ℕ) : ℝ) := by
        have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkK
        push_cast; linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
      have h2 := (div_lt_iff₀ hε).mp hk1
      linarith
    have h1 := (abs_lt.mp hk_ball).2
    have h2 := hge k
    linarith
  rw [Measure.real, ← ENNReal.toReal_ofReal hd0]
  exact ENNReal.toReal_mono (measure_ne_top ν _) hENN

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
private lemma ergodicVAdd_of_mem_extremePoints {ν : Measure X}
    (hν : ν ∈ Set.extremePoints ℝ≥0∞
      {μ : Measure X | VAddInvariantMeasure (Fin N → ℤ) X μ ∧ μ Set.univ = 1}) :
    ErgodicVAdd (Fin N → ℤ) X ν := by
  let G := Multiplicative (Fin N → ℤ)
  have hcount : Countable G := Countable.of_equiv (Fin N → ℤ) Multiplicative.ofAdd
  have hmeas_smul : MeasurableConstSMul G X :=
    ⟨fun g ↦ (continuous_const_vadd g.toAdd).measurable⟩
  have hinv_iff : ∀ μ : Measure X,
      SMulInvariantMeasure G X μ ↔ VAddInvariantMeasure (Fin N → ℤ) X μ := fun μ ↦
    ⟨fun h ↦ ⟨fun g s hs ↦ h.measure_preimage_smul (Multiplicative.ofAdd g) hs⟩,
      fun h ↦ ⟨fun g s hs ↦ h.measure_preimage_vadd g.toAdd hs⟩⟩
  have hset_eq : TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq G X 1 =
      {μ : Measure X | VAddInvariantMeasure (Fin N → ℤ) X μ ∧ μ Set.univ = 1} := by
    ext μ
    simp [TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff, hinv_iff]
  have herg_smul : ErgodicSMul G X ν :=
    ErgodicSMul.of_mem_extremePoints (hset_eq.symm ▸ hν)
  have hinv_ν : VAddInvariantMeasure (Fin N → ℤ) X ν := hν.1.1
  exact ⟨fun hs hpre ↦ herg_smul.aeconst_of_forall_preimage_smul_ae_eq hs fun g ↦ hpre g.toAdd⟩

omit [T2Space X] [SecondCountableTopology X] in
private lemma mem_extremePoints_measure_of_weakDualInvState
    {ψ_star : WeakDual ℝ C(X, ℝ)}
    (hψ_starS : ψ_star ∈ Set.extremePoints ℝ (weakDualInvStateSet (N := N) (X := X)))
    {ν_star : Measure X} [VAddInvariantMeasure (Fin N → ℤ) X ν_star] [IsProbabilityMeasure ν_star]
    (hν_star_eq : ∀ f : C(X, ℝ), ∫ x, f x ∂ν_star = ψ_star f)
    (hν_star_uniq : ∀ μ : Measure X,
      VAddInvariantMeasure (Fin N → ℤ) X μ ∧ IsProbabilityMeasure μ ∧
        (∀ f : C(X, ℝ), ∫ x, f x ∂μ = ψ_star f) → μ = ν_star) :
    ν_star ∈ Set.extremePoints ℝ≥0∞
      {μ : Measure X | VAddInvariantMeasure (Fin N → ℤ) X μ ∧ μ Set.univ = 1} := by
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨inferInstance, measure_univ⟩, ?_⟩
  rintro ν₁ ⟨hinv₁, huniv₁⟩ ν₂ ⟨hinv₂, huniv₂⟩ ⟨a, b, ha, hb, hab, hcomb⟩
  have hprob₁ : IsProbabilityMeasure ν₁ := ⟨huniv₁⟩
  have hprob₂ : IsProbabilityMeasure ν₂ := ⟨huniv₂⟩
  have ha_top : a ≠ ⊤ := fun htop ↦ by simp [htop] at hab
  have hb_top : b ≠ ⊤ := fun htop ↦ by simp [htop] at hab
  have hψ₁S := measureToWeakDual_mem_weakDualInvStateSet (N := N) ν₁
  have hψ₂S := measureToWeakDual_mem_weakDualInvStateSet (N := N) ν₂
  have hseg : ψ_star ∈ openSegment ℝ (measureToWeakDual ν₁) (measureToWeakDual ν₂) := by
    refine ⟨a.toReal, b.toReal, ENNReal.toReal_pos ha.ne' ha_top,
      ENNReal.toReal_pos hb.ne' hb_top,
      by rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one], ?_⟩
    refine DFunLike.ext _ _ fun f ↦ ?_
    change a.toReal * (∫ x, f x ∂ν₁) + b.toReal * (∫ x, f x ∂ν₂) = ψ_star f
    have hfin₁ : IsFiniteMeasure (a • ν₁) := ⟨by simp [ha_top.lt_top]⟩
    have hfin₂ : IsFiniteMeasure (b • ν₂) := ⟨by simp [hb_top.lt_top]⟩
    calc a.toReal * (∫ x, f x ∂ν₁) + b.toReal * (∫ x, f x ∂ν₂)
        = (∫ x, f x ∂(a • ν₁)) + (∫ x, f x ∂(b • ν₂)) := by simp [integral_smul_measure]
      _ = ∫ x, f x ∂(a • ν₁ + b • ν₂) :=
          (integral_add_measure (integrable_continuousMap_compact f)
            (integrable_continuousMap_compact f)).symm
      _ = ∫ x, f x ∂ν_star := by rw [hcomb]
      _ = ψ_star f := hν_star_eq f
  have hψ₁_eq : measureToWeakDual ν₁ = ψ_star := hψ_starS.2 hψ₁S hψ₂S hseg
  exact hν_star_uniq ν₁ ⟨hinv₁, hprob₁, fun f ↦ DFunLike.congr_fun hψ₁_eq f⟩

/-- **Compact $\mathbb{Z}^N$-action ergodic attainment**: on a compact second-countable Hausdorff
Borel $\mathbb{Z}^N$-space $X$, suppose $U \subseteq X$ is open, $x_0 \in X$ has a dense
$\mathbb{Z}^N$-orbit, and every $\mathbb{Z}^N$-invariant Borel probability measure $\nu$ gives zero
measure to the boundary $\overline{U} \setminus U$ (i.e., $\nu(\overline{U}) = \nu(U)$). Then there
exists an ergodic $\mathbb{Z}^N$-invariant Borel probability measure $\nu$ on $X$ such that
$d^*(U_{x_0}) = \nu(U)$. -/
theorem exists_ergodic_vaddInvariant_measure_eq_upperBanachDensityZN
    {U : Set X} (hU : IsOpen U)
    {x₀ : X} (hdense : Dense (Set.range fun a : Fin N → ℤ ↦ a +ᵥ x₀))
    (hbdry : ∀ (ν : Measure X), [VAddInvariantMeasure (Fin N → ℤ) X ν] →
      [IsProbabilityMeasure ν] → ν (closure U) = ν U) :
    ∃ ν : Measure X, ErgodicVAdd (Fin N → ℤ) X ν ∧ IsProbabilityMeasure ν ∧
      upperBanachDensityZN (hittingSet (N := N) U x₀) = ν.real U := by
  set d : ℝ := upperBanachDensityZN (hittingSet (N := N) U x₀)
  have hd0 : 0 ≤ d := upperBanachDensityZN_nonneg _
  let S : Set (WeakDual ℝ C(X, ℝ)) := weakDualInvStateSet (N := N) (X := X)
  let M : Set (WeakDual ℝ C(X, ℝ)) :=
    {ψ ∈ S | ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → (∀ x ∈ closure U, 1 ≤ f x) → d ≤ ψ f}
  have hM_mem_iff : ∀ {ψ : WeakDual ℝ C(X, ℝ)} {ν : Measure X},
      VAddInvariantMeasure (Fin N → ℤ) X ν → IsProbabilityMeasure ν →
      (∀ f : C(X, ℝ), ∫ x, f x ∂ν = ψ f) →
      (ψ ∈ M ↔ ν.real U = d) := by
    intro ψ ν hinv hprob hν_eq
    have hψS : ψ ∈ S := by
      have heq : ψ = measureToWeakDual ν := DFunLike.ext _ _ fun f ↦ (hν_eq f).symm
      rw [heq]
      exact measureToWeakDual_mem_weakDualInvStateSet ν
    have hbdry_real : ν.real (closure U) = ν.real U := by simp [Measure.real, hbdry ν]
    have hle_d : ν.real U ≤ d := open_measure_le_upperBanachDensityZN_hittingSet hU hdense ν
    constructor
    · intro hψM
      have hreg : ν.Regular := regular_of_compact_t2_secondCountable ν
      have hENN : ENNReal.ofReal d ≤ ν (closure U) := by
        rw [isClosed_closure.isCompact.measure_eq_biInf_integral_hasCompactSupport ν]
        refine le_iInf fun f ↦ le_iInf fun hf_cont ↦ le_iInf fun _ ↦ le_iInf fun hf1 ↦
          le_iInf fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
        have hψf : ∫ x, f x ∂ν = ψ ⟨f, hf_cont⟩ := hν_eq ⟨f, hf_cont⟩
        rw [hψf]
        exact hψM.2 ⟨f, hf_cont⟩ hf0 (fun x hx ↦ (hf1 hx).ge)
      have hge_d : d ≤ ν.real (closure U) := by
        rw [Measure.real, ← ENNReal.toReal_ofReal hd0]
        exact ENNReal.toReal_mono (measure_ne_top ν _) hENN
      linarith
    · intro heq_d
      refine ⟨hψS, fun f hf0 hf1 ↦ ?_⟩
      rw [← hν_eq f, ← heq_d, ← hbdry_real]
      have hENN : ν (closure U) ≤ ENNReal.ofReal (∫ x, f x ∂ν) :=
        (integrable_continuousMap_compact f).measure_le_integral (Eventually.of_forall hf0) hf1
      rw [Measure.real, ← ENNReal.toReal_ofReal (integral_nonneg hf0)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  have hM_closed : IsClosed M := by
    have h2 : M = S ∩ ⋂ f : C(X, ℝ), ⋂ (_ : ∀ x, 0 ≤ f x),
        ⋂ (_ : ∀ x ∈ closure U, 1 ≤ f x), {ψ : WeakDual ℝ C(X, ℝ) | d ≤ ψ f} := by
      ext ψ; simp [M]
    rw [h2]
    exact isClosed_weakDualInvStateSet.inter <|
      isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (WeakDual.continuous_eval continuous_id f)
  have hM_compact : IsCompact M :=
    isCompact_weakDualInvStateSet.of_isClosed_subset hM_closed fun _ h ↦ h.1
  obtain ⟨ν₀, hinv₀, hprob₀, hν₀_ge⟩ := exists_vaddInvariant_measure_closure_ge (N := N) U x₀
  have hν₀_eq : ν₀.real U = d := by
    have hle : ν₀.real U ≤ d := open_measure_le_upperBanachDensityZN_hittingSet hU hdense ν₀
    have hbd : ν₀.real (closure U) = ν₀.real U := by simp [Measure.real, hbdry ν₀]
    linarith
  have hM_nonempty : M.Nonempty :=
    ⟨measureToWeakDual ν₀,
      (hM_mem_iff hinv₀ hprob₀ fun f ↦ (measureToWeakDual_apply ν₀ f).symm).mpr hν₀_eq⟩
  have hM_extreme : IsExtreme ℝ S M := by
    refine ⟨fun _ h ↦ h.1, ?_⟩
    rintro ψ₁ hψ₁S ψ₂ hψ₂S ψ hψM ⟨a, b, ha, hb, hab, hcomb⟩
    obtain ⟨ν₁, ⟨hinv₁, hprob₁, hν₁_eq⟩, -⟩ := existsUnique_measure_of_weakDualInvState hψ₁S
    obtain ⟨ν₂, ⟨hinv₂, hprob₂, hν₂_eq⟩, -⟩ := existsUnique_measure_of_weakDualInvState hψ₂S
    let ν : Measure X := ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂
    have hinv_ν : VAddInvariantMeasure (Fin N → ℤ) X ν := by dsimp only [ν]; infer_instance
    have hprob_ν : IsProbabilityMeasure ν := ⟨by
      simp only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one]⟩
    have hν_eq : ∀ f : C(X, ℝ), ∫ x, f x ∂ν = ψ f := fun f ↦ by
      have hfin₁ : IsFiniteMeasure (ENNReal.ofReal a • ν₁) := ⟨by simp⟩
      have hfin₂ : IsFiniteMeasure (ENNReal.ofReal b • ν₂) := ⟨by simp⟩
      calc ∫ x, f x ∂ν
          = (∫ x, f x ∂(ENNReal.ofReal a • ν₁)) + (∫ x, f x ∂(ENNReal.ofReal b • ν₂)) :=
            integral_add_measure (integrable_continuousMap_compact f)
              (integrable_continuousMap_compact f)
        _ = a * (∫ x, f x ∂ν₁) + b * (∫ x, f x ∂ν₂) := by
            simp [integral_smul_measure, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le]
        _ = a * ψ₁ f + b * ψ₂ f := by rw [hν₁_eq f, hν₂_eq f]
        _ = (a • ψ₁ + b • ψ₂) f := rfl
        _ = ψ f := by rw [hcomb]
    have hνU : ν.real U = d := (hM_mem_iff hinv_ν hprob_ν hν_eq).mp hψM
    have hlin : ν.real U = a * ν₁.real U + b * ν₂.real U := by
      simp only [ν, Measure.real, add_apply, smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν₁ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν₂ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le]
    have hle₁ : ν₁.real U ≤ d := open_measure_le_upperBanachDensityZN_hittingSet hU hdense ν₁
    have hle₂ : ν₂.real U ≤ d := open_measure_le_upperBanachDensityZN_hittingSet hU hdense ν₂
    have heq₁ : ν₁.real U = d := by
      by_contra hne
      have hmul₁ : a * ν₁.real U < a * d := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle₁ hne) ha
      have hmul₂ : b * ν₂.real U ≤ b * d := mul_le_mul_of_nonneg_left hle₂ hb.le
      have hsum_d : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
      linarith
    exact (hM_mem_iff hinv₁ hprob₁ hν₁_eq).mpr heq₁
  obtain ⟨ψ_star, hψ_starM⟩ := hM_compact.extremePoints_nonempty hM_nonempty
  have hψ_starS : ψ_star ∈ Set.extremePoints ℝ S :=
    hM_extreme.extremePoints_subset_extremePoints hψ_starM
  obtain ⟨ν_star, ⟨hinv_star, hprob_star, hν_star_eq⟩, hν_star_uniq⟩ :=
    existsUnique_measure_of_weakDualInvState hψ_starS.1
  have hν_star_ext := mem_extremePoints_measure_of_weakDualInvState hψ_starS hν_star_eq hν_star_uniq
  have hν_star_U : ν_star.real U = d :=
    (hM_mem_iff hinv_star hprob_star hν_star_eq).mp (extremePoints_subset hψ_starM)
  exact ⟨ν_star, ergodicVAdd_of_mem_extremePoints hν_star_ext, hprob_star, hν_star_U.symm⟩

end CompactActionCorrespondence

section BinaryShiftSpace

open SymbolicDynamics.FullShift

/-- The Boolean indicator configuration $\mathbf{1}_E : \mathbb{Z}^N \to \mathrm{Bool}$ of a subset
$E \subseteq \mathbb{Z}^N$, sending $a \in E$ to `true` and $a \notin E$ to `false`. -/
noncomputable def indicatorBool {N : ℕ} (E : Set (Fin N → ℤ)) : (Fin N → ℤ) → Bool := by
  classical
  exact fun a ↦ decide (a ∈ E)

lemma indicatorBool_def {N : ℕ} (E : Set (Fin N → ℤ)) [DecidablePred (· ∈ E)] :
    indicatorBool E = fun a ↦ decide (a ∈ E) := by
  classical
  funext a; simp [indicatorBool]

@[simp, grind =]
lemma indicatorBool_apply_eq_true {N : ℕ} (E : Set (Fin N → ℤ)) (a : Fin N → ℤ) :
    indicatorBool E a = true ↔ a ∈ E := by
  classical
  simp [indicatorBool_def]

/-- The additive shift action of $\mathbb{Z}^N$ on a subshift $S \subseteq 2^{\mathbb{Z}^N}$ given
by $a +ᵥ \omega = \mathrm{shift}\, a\, \omega$, i.e., $(a +ᵥ \omega)(b) = \omega(a + b)$. -/
instance instAddActionSubshift {N : ℕ} (S : Subshift Bool (Fin N → ℤ)) :
    AddAction (Fin N → ℤ) S where
  vadd a x := S.restrictShift a x
  zero_vadd x := Subshift.restrictShift_zero S x
  add_vadd a b x := by
    change S.restrictShift (a + b) x = S.restrictShift a (S.restrictShift b x)
    rw [add_comm a b, Subshift.restrictShift_add]

@[simp]
lemma coe_vadd_subshift {N : ℕ} {S : Subshift Bool (Fin N → ℤ)} (a : Fin N → ℤ) (x : S) :
    ((a +ᵥ x : S) : (Fin N → ℤ) → Bool) = shift a (x : (Fin N → ℤ) → Bool) :=
  rfl

instance instContinuousConstVAddSubshift {N : ℕ} (S : Subshift Bool (Fin N → ℤ)) :
    ContinuousConstVAdd (Fin N → ℤ) S :=
  ⟨fun a ↦ Subshift.continuous_restrictShift S a⟩

/-- The orbit closure $\overline{\mathcal{O}(\mathbf{1}_E)}$ of $\mathbf{1}_E$ in the binary shift
space $2^{\mathbb{Z}^N}$, bundled as a `SymbolicDynamics.FullShift.Subshift Bool (Fin N → ℤ)`. -/
noncomputable def orbitClosure {N : ℕ} (E : Set (Fin N → ℤ)) : Subshift Bool (Fin N → ℤ) :=
  Subshift.hull {indicatorBool E}

lemma orbitClosure_def {N : ℕ} (E : Set (Fin N → ℤ)) :
    orbitClosure E = Subshift.hull {indicatorBool E} :=
  rfl

/-- The canonical basepoint $\mathbf{1}_E$ viewed as an element of `orbitClosure E`. -/
noncomputable def originPoint {N : ℕ} (E : Set (Fin N → ℤ)) : orbitClosure E :=
  ⟨indicatorBool E, Subshift.subset_hull {indicatorBool E} rfl⟩

lemma originPoint_def {N : ℕ} (E : Set (Fin N → ℤ)) :
    (originPoint E : (Fin N → ℤ) → Bool) = indicatorBool E :=
  rfl

@[simp, grind =]
lemma coe_originPoint {N : ℕ} (E : Set (Fin N → ℤ)) :
    ((originPoint E : orbitClosure E) : (Fin N → ℤ) → Bool) = indicatorBool E :=
  rfl

/-- The clopen origin cylinder $V = \{\omega \in \overline{\mathcal{O}(\mathbf{1}_E)} \mid
\omega(0) = \mathrm{true}\}$ inside `orbitClosure E`. -/
def originCylinder {N : ℕ} (E : Set (Fin N → ℤ)) : Set (orbitClosure E) :=
  {x | (x : (Fin N → ℤ) → Bool) 0 = true}

lemma originCylinder_def {N : ℕ} (E : Set (Fin N → ℤ)) :
    originCylinder E = {x : orbitClosure E | (x : (Fin N → ℤ) → Bool) 0 = true} :=
  rfl

@[simp, grind =]
lemma mem_originCylinder_iff {N : ℕ} {E : Set (Fin N → ℤ)} {x : orbitClosure E} :
    x ∈ originCylinder E ↔ (x : (Fin N → ℤ) → Bool) 0 = true :=
  Iff.rfl

/-- The origin cylinder inside `orbitClosure E` is clopen. -/
theorem isClopen_originCylinder {N : ℕ} (E : Set (Fin N → ℤ)) :
    IsClopen (originCylinder E) := by
  have hcont : Continuous (fun x : orbitClosure E ↦ (x : (Fin N → ℤ) → Bool) 0) :=
    (continuous_apply (0 : Fin N → ℤ)).comp continuous_subtypeVal
  have hpre : originCylinder E =
      (fun x : orbitClosure E ↦ (x : (Fin N → ℤ) → Bool) 0) ⁻¹' {true} := rfl
  rw [hpre]
  exact ⟨isClosed_discrete ({true} : Set Bool) |>.preimage hcont,
    isOpen_discrete ({true} : Set Bool) |>.preimage hcont⟩

/-- The $\mathbb{Z}^N$-orbit of `originPoint E` is dense in `orbitClosure E`. -/
theorem dense_orbit_originPoint {N : ℕ} (E : Set (Fin N → ℤ)) :
    Dense (Set.range fun a : Fin N → ℤ ↦ a +ᵥ originPoint E) := by
  rw [dense_iff_closure_eq]
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [closure_subtype]
  have hx : (x : (Fin N → ℤ) → Bool) ∈
      closure (⋃ a : Fin N → ℤ, shift a '' ({indicatorBool E} : Set ((Fin N → ℤ) → Bool))) :=
    x.property
  have himg : ((↑) : orbitClosure E → (Fin N → ℤ) → Bool) ''
      Set.range (fun a : Fin N → ℤ ↦ a +ᵥ originPoint E) =
      ⋃ a : Fin N → ℤ, shift a '' ({indicatorBool E} : Set ((Fin N → ℤ) → Bool)) := by
    ext ω
    simp [Set.mem_image, Set.mem_range]
  rw [himg]
  exact hx

/-- The hitting-time set of `originCylinder E` at `originPoint E` equals $E$. -/
@[simp, grind =]
theorem hittingSet_originCylinder_originPoint {N : ℕ} (E : Set (Fin N → ℤ)) :
    hittingSet (N := N) (originCylinder E) (originPoint E) = E := by
  ext a
  simp [mem_hittingSet_iff, mem_originCylinder_iff, shift_apply]

/-- **Furstenberg's correspondence principle on $\mathbb{Z}^N$**: for every subset
$E \subseteq \mathbb{Z}^N$, on the compact second-countable Hausdorff Borel $\mathbb{Z}^N$-space
$X = \overline{\mathcal{O}(\mathbf{1}_E)} \subseteq 2^{\mathbb{Z}^N}$ with clopen origin cylinder
$V = \{\omega \in X \mid \omega(0) = \mathrm{true}\}$, there exists an ergodic
$\mathbb{Z}^N$-invariant Borel probability measure $\nu$ on $X$ such that:
1. $d^*(E) = \nu(V)$,
2. $\nu(\bigcap_{a \in F} (-a) +ᵥ V) \le d^*(\bigcap_{a \in F} (E - \{a\}))$ for every finite
   $F \subset \mathbb{Z}^N$,
3. $\nu(\bigcap_{a \in F} a +ᵥ V) \le d^*(\bigcap_{a \in F} (a +ᵥ E))$ and
   $\nu(\bigcap_{a \in F} a +ᵥ V) \le d^*(\bigcap_{a \in F} (E + \{a\}))$ for every finite
   $F \subset \mathbb{Z}^N$. -/
theorem furstenberg_correspondence_ZN {N : ℕ} (E : Set (Fin N → ℤ)) :
    ∃ ν : Measure (orbitClosure E),
      ErgodicVAdd (Fin N → ℤ) (orbitClosure E) ν ∧ IsProbabilityMeasure ν ∧
      upperBanachDensityZN E = ν.real (originCylinder E) ∧
      (∀ F : Finset (Fin N → ℤ),
        ν.real (⋂ a ∈ F, (-a) +ᵥ originCylinder E) ≤
          upperBanachDensityZN (⋂ a ∈ F, (E - {a}))) ∧
      (∀ F : Finset (Fin N → ℤ),
        ν.real (⋂ a ∈ F, a +ᵥ originCylinder E) ≤
          upperBanachDensityZN (⋂ a ∈ F, (a +ᵥ E))) ∧
      (∀ F : Finset (Fin N → ℤ),
        ν.real (⋂ a ∈ F, a +ᵥ originCylinder E) ≤
          upperBanachDensityZN (⋂ a ∈ F, (E + {a}))) := by
  have hsc : SecondCountableTopology (orbitClosure E) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have hclopen : IsClopen (originCylinder E) := isClopen_originCylinder E
  have hdense : Dense (Set.range fun a : Fin N → ℤ ↦ a +ᵥ originPoint E) :=
    dense_orbit_originPoint E
  have hbdry : ∀ (ν : Measure (orbitClosure E)),
      [VAddInvariantMeasure (Fin N → ℤ) (orbitClosure E) ν] →
      [IsProbabilityMeasure ν] →
      ν (closure (originCylinder E)) = ν (originCylinder E) := fun ν _ _ ↦ by
    rw [hclopen.isClosed.closure_eq]
  obtain ⟨ν, herg, hprob, hEq⟩ :=
    exists_ergodic_vaddInvariant_measure_eq_upperBanachDensityZN hclopen.isOpen hdense hbdry
  have hhit : hittingSet (N := N) (originCylinder E) (originPoint E) = E :=
    hittingSet_originCylinder_originPoint E
  rw [hhit] at hEq
  refine ⟨ν, herg, hprob, hEq, fun F ↦ ?_, fun F ↦ ?_, fun F ↦ ?_⟩
  · simpa only [hhit] using
      iInter_neg_vadd_measure_le_upperBanachDensityZN hclopen.isOpen hdense F ν
  · simpa only [hhit] using
      iInter_vadd_measure_le_upperBanachDensityZN hclopen.isOpen hdense F ν
  · simpa only [hhit] using
      iInter_vadd_measure_le_upperBanachDensityZN_add_singleton hclopen.isOpen hdense F ν

end BinaryShiftSpace

section SeparationWitnesses

/-- `[Nontrivial]` Furstenberg witness on the even-coordinate lattice $(2\mathbb{Z})^N$ ($N \ge 1$):
its orbit closure is nontrivial and carries an ergodic invariant probability measure assigning
strictly intermediate mass $0 < \nu(V) < 1$ to the origin cylinder. -/
theorem exists_furstenberg_witness_evenCoordSet {N : ℕ} (hN : 0 < N) :
    Nontrivial (orbitClosure (evenCoordSet N)) ∧
      ∃ ν : Measure (orbitClosure (evenCoordSet N)),
        ErgodicVAdd (Fin N → ℤ) (orbitClosure (evenCoordSet N)) ν ∧
        IsProbabilityMeasure ν ∧
        0 < ν.real (originCylinder (evenCoordSet N)) ∧
        ν.real (originCylinder (evenCoordSet N)) < 1 := by
  let e : Fin N → ℤ := fun _ ↦ 1
  have hne : originPoint (evenCoordSet N) ≠ e +ᵥ originPoint (evenCoordSet N) := by
    intro h
    have h0 := congrArg (fun x : orbitClosure (evenCoordSet N) ↦
      (x : (Fin N → ℤ) → Bool) 0) h
    simp only [coe_originPoint, coe_vadd_subshift, SymbolicDynamics.FullShift.shift_apply,
      add_zero] at h0
    have htrue : indicatorBool (evenCoordSet N) 0 = true :=
      (indicatorBool_apply_eq_true _ _).mpr fun _ ↦ ⟨0, by simp⟩
    have hfalse : indicatorBool (evenCoordSet N) e ≠ true := by
      intro hmem
      have hall := (indicatorBool_apply_eq_true _ _).mp hmem
      rw [mem_evenCoordSet_iff] at hall
      exact Int.not_even_one (hall ⟨0, hN⟩)
    exact hfalse (h0.symm.trans htrue)
  obtain ⟨ν, herg, hprob, hEq, -, -, -⟩ := furstenberg_correspondence_ZN (evenCoordSet N)
  refine ⟨⟨⟨originPoint (evenCoordSet N), e +ᵥ originPoint (evenCoordSet N), hne⟩⟩,
    ν, herg, hprob, ?_, ?_⟩
  · rw [← hEq]; exact upperBanachDensityZN_evenCoordSet_pos N
  · rw [← hEq]; exact upperBanachDensityZN_evenCoordSet_lt_one hN

/-- Extremal Furstenberg witnesses on $\mathbb{Z}^N$ ($N \ge 1$): `Set.univ` gives an ergodic
invariant probability measure with $\nu(V) = 1$, while `∅` gives $\nu(V) = 0$. -/
theorem exists_furstenberg_witness_univ_and_empty {N : ℕ} (hN : 0 < N) :
    Nontrivial (Fin N → ℤ) ∧
      (∃ ν : Measure (orbitClosure (Set.univ : Set (Fin N → ℤ))),
        ErgodicVAdd (Fin N → ℤ) (orbitClosure (Set.univ : Set (Fin N → ℤ))) ν ∧
        IsProbabilityMeasure ν ∧
        ν.real (originCylinder (Set.univ : Set (Fin N → ℤ))) = 1) ∧
      (∃ ν : Measure (orbitClosure (∅ : Set (Fin N → ℤ))),
        ErgodicVAdd (Fin N → ℤ) (orbitClosure (∅ : Set (Fin N → ℤ))) ν ∧
        IsProbabilityMeasure ν ∧
        ν.real (originCylinder (∅ : Set (Fin N → ℤ))) = 0) := by
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨ν₁, herg₁, hprob₁, hEq₁, -, -, -⟩ :=
    furstenberg_correspondence_ZN (Set.univ : Set (Fin N → ℤ))
  obtain ⟨ν₀, herg₀, hprob₀, hEq₀, -, -, -⟩ :=
    furstenberg_correspondence_ZN (∅ : Set (Fin N → ℤ))
  refine ⟨inferInstance,
    ⟨ν₁, herg₁, hprob₁, hEq₁.symm.trans upperBanachDensityZN_univ⟩,
    ⟨ν₀, herg₀, hprob₀, hEq₀.symm.trans upperBanachDensityZN_empty⟩⟩

end SeparationWitnesses

end Dynamics
