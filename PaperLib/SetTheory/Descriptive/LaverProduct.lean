module

public import PaperLib.SetTheory.Descriptive.EllentuckTopology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.UnitInterval

import PaperLib.SetTheory.Descriptive.CarlsonIdempotent
import PaperLib.SetTheory.Descriptive.TotallyImperfect
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Pi
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Topology.Baire.BaireMeasurableMap
import TauCeti.Topology.MetricSpace.Perfect
import TauCeti.Topology.MetricSpace.Polish.Pi
import TauCeti.Topology.Perfect

/-!
# Laver's Infinite-Product Convergence Theorem and Polish Cube Corollaries

This module formalizes Laver's infinite-product convergence theorem (R. Laver, *Products of
infinitely many perfect trees*, J. London Math. Soc. (2) 29 (1984), no. 3, 385–396) on countable
products of Cantor and Polish spaces, proved via Carlson's minimal idempotent ultrafilter
construction on variable words over growing finite alphabets, together with finite-support base
cases, hypothesis-sharpness counterexamples, and stagewise Cantor-cube fusion in comeagre subsets
of countable Polish products.

Given a sequence of functions $f_n : \prod_{m \in \mathbb{N}} Q_m \to [0, 1]$ on a countable
product of nonempty perfect Polish spaces that are continuous, Baire-measurable, or Borel
measurable, there exist an infinite index set $N \in [\mathbb{N}]^\infty$, compact nonempty
perfect subsets $P_m \subseteq Q_m$, and a limit map $g$ continuous on $\prod_{m \in \mathbb{N}}
P_m$ such that the subsequence $(f_{N(k)})_{k \in \mathbb{N}}$ converges uniformly to $g$ on
$\prod_{m \in \mathbb{N}} P_m$ and is globally nondecreasing or globally nonincreasing there.

## Main declarations

- `Descriptive.laver_finite_support`: finite-support base case for sequences
  $f_n : (\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})) \to [0, 1]$ depending on a common finite
  set of bit coordinates $F \subseteq \mathbb{N} \times \mathbb{N}$.
- `Descriptive.exists_not_laver_arbitrary`: sharpness counterexample constructed from a Bernstein
  set in $\mathbb{N} \to \mathrm{Bool}$, showing that arbitrary $[0, 1]$-valued sequences need not
  admit any convergent or monotone subsequence on any nonempty perfect cube.
- `Descriptive.exists_continuous_real_not_tendsto_perfectCube`: sharpness counterexample showing
  that replacing the compact codomain $[0, 1]$ by $\mathbb{R}$ fails even for constant continuous
  functions.
- `Descriptive.exists_cantorCube_subset_of_mem_residual`: stagewise fusion theorem embedding a
  compact perfect Cantor cube inside any comeagre subset of a countable product of nonempty perfect
  Polish spaces.
- `Descriptive.laver_continuous`: Laver's infinite-product convergence theorem for continuous
  sequences $f_n : (\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})) \to [0, 1]$.
- `Descriptive.laver_continuous_perfectCube`, `Descriptive.laver_continuous_polish`:
  universe-polymorphic transfers to products of nonempty perfect subsets of Polish spaces and
  products of nonempty perfect Polish spaces.
- `Descriptive.laver_baireMeasurable`, `Descriptive.laver_borelMeasurable`:
  universe-polymorphic extensions to Baire-measurable and Borel measurable sequences on countable
  products of nonempty perfect Polish spaces.

## References

* Waldemar Hołubowski, Sławomir Kusiński, *On the methods of reduction of some types of
  Marczewski-Burstin measurable functions to continuous functions on products of perfect sets*,
  arXiv:2506.06458 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal

namespace Descriptive

/-! ### Finite-support base case and hypothesis-sharpness counterexamples -/

section BaseCaseAndSharpness

private noncomputable def strictMonoSubseqAux {α : Type*} [LinearOrder α] (u : ℕ → α)
    (M : ℕ) (hnoPeak : ∀ n : ℕ, M < n → ∃ m : ℕ, n < m ∧ u n ≤ u m) :
    ℕ → {m : ℕ // M < m} :=
  Nat.rec ⟨M + 1, Nat.lt_succ_self M⟩ fun _ cur ↦
    ⟨(hnoPeak cur.val cur.property).choose, lt_trans cur.property
        (hnoPeak cur.val cur.property).choose_spec.1⟩

private lemma exists_infSubNat_monotone_or_antitone {α : Type*} [LinearOrder α] (u : ℕ → α) :
    ∃ N : InfSubNat, Monotone (u ∘ N.enum) ∨ Antitone (u ∘ N.enum) := by
  let S : Set ℕ := {n : ℕ | ∀ m : ℕ, n ≤ m → u m ≤ u n}
  by_cases hS : S.Infinite
  · refine ⟨⟨S, hS⟩, Or.inr fun i j hij ↦ ?_⟩
    have hi : (⟨S, hS⟩ : InfSubNat).enum i ∈ S := InfSubNat.enum_mem ⟨S, hS⟩ i
    exact hi _ ((InfSubNat.enum_le_enum ⟨S, hS⟩).mpr hij)
  · have hfin : S.Finite := Set.not_infinite.mp hS
    let M : ℕ := hfin.toFinset.sup id
    have hnoPeak : ∀ n : ℕ, M < n → ∃ m : ℕ, n < m ∧ u n ≤ u m := by
      intro n hn
      have hnS : n ∉ S := fun hmem ↦
        (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)).not_gt hn
      simp only [S, Set.mem_ofPred_eq, not_forall, not_le] at hnS
      obtain ⟨m, hnm, hlt⟩ := hnS
      have hne : n ≠ m := fun h ↦ by subst h; exact lt_irrefl _ hlt
      exact ⟨m, lt_of_le_of_ne hnm hne, hlt.le⟩
    let ψ : ℕ → {m : ℕ // M < m} := strictMonoSubseqAux u M hnoPeak
    let φ : ℕ → ℕ := fun k ↦ (ψ k).val
    have hφ_step : ∀ k : ℕ, φ k < φ (k + 1) ∧ u (φ k) ≤ u (φ (k + 1)) := fun k ↦
      (hnoPeak (ψ k).val (ψ k).property).choose_spec
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hφ_step k).1
    have hu_mono : Monotone (u ∘ φ) := monotone_nat_of_le_succ fun k ↦ (hφ_step k).2
    let N : InfSubNat := InfSubNat.ofStrictMono φ hφ_strict
    have h_eq : N.enum = φ :=
      (StrictMono.range_inj_of_wellFoundedLT N.strictMono_enum hφ_strict).mp N.range_enum
    exact ⟨N, Or.inl (h_eq ▸ hu_mono)⟩

private lemma exists_tendsto_of_monotone_or_antitone_unitInterval (v : ℕ → unitInterval)
    (hv : Monotone v ∨ Antitone v) :
    ∃ c : unitInterval, Tendsto (fun k ↦ (v k : ℝ)) atTop (𝓝 (c : ℝ)) := by
  rcases hv with hmono | hanti
  · have hmonoR : Monotone (fun k ↦ (v k : ℝ)) := fun _ _ h ↦ hmono h
    have hbdd : BddAbove (Set.range fun k ↦ (v k : ℝ)) :=
        ⟨1, by rintro _ ⟨k, rfl⟩; exact (v k).property.2⟩
    let cR : ℝ := ⨆ k : ℕ, (v k : ℝ)
    have hc0 : 0 ≤ cR := le_trans (v 0).property.1 (le_ciSup hbdd 0)
    have hc1 : cR ≤ 1 := ciSup_le fun k ↦ (v k).property.2
    exact ⟨⟨cR, hc0, hc1⟩, tendsto_atTop_ciSup hmonoR hbdd⟩
  · have hantiR : Antitone (fun k ↦ (v k : ℝ)) := fun _ _ h ↦ hanti h
    have hbdd : BddBelow (Set.range fun k ↦ (v k : ℝ)) :=
        ⟨0, by rintro _ ⟨k, rfl⟩; exact (v k).property.1⟩
    let cR : ℝ := ⨅ k : ℕ, (v k : ℝ)
    have hc0 : 0 ≤ cR := le_ciInf fun k ↦ (v k).property.1
    have hc1 : cR ≤ 1 := le_trans (ciInf_le hbdd 0) (v 0).property.2
    exact ⟨⟨cR, hc0, hc1⟩, tendsto_atTop_ciInf hantiR hbdd⟩

private lemma isClosed_cylinder_compl_finset (F : Finset (ℕ × ℕ)) (m : ℕ) :
    IsClosed {z : ℕ → Bool | ∀ j : ℕ, (m, j) ∈ F → z j = false} := by
  have heq : {z : ℕ → Bool | ∀ j : ℕ, (m, j) ∈ F → z j = false} =
      ⋂ j : ℕ, ⋂ (_ : (m, j) ∈ F), {z : ℕ → Bool | z j = false} := by
    ext z
    simp
  rw [heq]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  exact (isClosed_discrete ({false} : Set Bool)).preimage
    (continuous_apply (A := fun _ : ℕ ↦ Bool) j)

private lemma perfect_cylinder_compl_finset (F : Finset (ℕ × ℕ)) (m : ℕ) :
    Perfect {z : ℕ → Bool | ∀ j : ℕ, (m, j) ∈ F → z j = false} := by
  let C : Set (ℕ → Bool) := {z : ℕ → Bool | ∀ j : ℕ, (m, j) ∈ F → z j = false}
  refine ⟨isClosed_cylinder_compl_finset F m, preperfect_iff_nhds.mpr fun z hz U hU ↦ ?_⟩
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨J, t, ht, hJt⟩ := hU
  let k₀ : ℕ := max (J.sup id) (F.sup Prod.snd) + 1
  have hkJ : k₀ ∉ J := fun hk ↦ by
    have hle : k₀ ≤ J.sup id := Finset.le_sup (f := id) hk
    omega
  have hkF : (m, k₀) ∉ F := fun hk ↦ by
    have hle : k₀ ≤ F.sup Prod.snd := Finset.le_sup (f := Prod.snd) hk
    omega
  classical
  let w : ℕ → Bool := Function.update z k₀ (!z k₀)
  have hwU : w ∈ U := by
    apply hJt
    intro i hi
    have hik : i ≠ k₀ := fun h ↦ hkJ (h ▸ hi)
    simpa [w, hik] using mem_of_mem_nhds (ht i)
  have hwC : w ∈ C := by
    intro j hj
    have hjk : j ≠ k₀ := fun h ↦ hkF (h ▸ hj)
    simpa [w, hjk] using hz j hj
  have hwne : w ≠ z := by
    intro h
    have := congrFun h k₀
    simp [w] at this
  exact ⟨w, ⟨hwU, hwC⟩, hwne⟩

/-- Finite-support case of Laver's infinite-product theorem: if a sequence of maps
$f_n : (\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})) \to [0, 1]$ depends only on a common finite
set $F \subseteq \mathbb{N} \times \mathbb{N}$ of bit coordinates, then there exist an infinite
index set $N$, compact nonempty perfect sets $P_m \subseteq \mathbb{N} \to \mathrm{Bool}$, and a
continuous limit $g$ on $\prod_{m \in \mathbb{N}} P_m$ to which $(f_{N(k)})_{k \in \mathbb{N}}$
converges both uniformly and monotonically. -/
theorem laver_finite_support (F : Finset (ℕ × ℕ))
    (f : ℕ → (ℕ → (ℕ → Bool)) → unitInterval)
    (hf : ∀ (n : ℕ) (x y : ℕ → (ℕ → Bool)),
      (∀ p ∈ F, x p.1 p.2 = y p.1 p.2) → f n x = f n y) :
    ∃ (N : InfSubNat) (P : ℕ → Set (ℕ → Bool))
      (g : (ℕ → (ℕ → Bool)) → unitInterval),
      (∀ m : ℕ, IsCompact (P m) ∧ Perfect (P m) ∧ (P m).Nonempty) ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  let P : ℕ → Set (ℕ → Bool) := fun m ↦ {z : ℕ → Bool | ∀ j : ℕ, (m, j) ∈ F → z j = false}
  let x₀ : ℕ → (ℕ → Bool) := fun _ _ ↦ false
  have hconst : ∀ (n : ℕ), ∀ x ∈ Set.univ.pi P, f n x = f n x₀ := by
    intro n x hx
    exact hf n x x₀ fun p hp ↦ hx p.1 (Set.mem_univ _) p.2 hp
  obtain ⟨N, hN⟩ := exists_infSubNat_monotone_or_antitone (fun n ↦ f n x₀)
  obtain ⟨c, hc⟩ := exists_tendsto_of_monotone_or_antitone_unitInterval
    (fun k ↦ f (N.enum k) x₀) hN
  refine ⟨N, P, fun _ ↦ c, ?_, continuous_const.continuousOn, ?_, ?_⟩
  · intro m
    have hperf := perfect_cylinder_compl_finset F m
    exact ⟨hperf.isClosed.isCompact, hperf, ⟨fun _ ↦ false, fun _ _ ↦ rfl⟩⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hc ε hε] with k hk x hx
    rw [hconst (N.enum k) x hx, dist_comm]
    exact hk
  · rcases hN with hmono | hanti
    · refine Or.inl fun k₁ k₂ hk x hx ↦ ?_
      rw [hconst (N.enum k₁) x hx, hconst (N.enum k₂) x hx]
      exact hmono hk
    · refine Or.inr fun k₁ k₂ hk x hx ↦ ?_
      rw [hconst (N.enum k₁) x hx, hconst (N.enum k₂) x hx]
      exact hanti hk

/-- Regularity cannot be dropped in Laver's theorem: there exists a sequence
$f_n : (\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})) \to [0, 1]$ such that for every infinite
subset $N \in [\mathbb{N}]^\infty$ and every family of nonempty perfect subsets
$P_m \subseteq \mathbb{N} \to \mathrm{Bool}$, some point $x \in \prod_{m \in \mathbb{N}} P_m$ makes
$(f_{N(k)}(x))_{k \in \mathbb{N}}$ diverge in $\mathbb{R}$ and fail both monotonicity and
antitonicity. -/
theorem exists_not_laver_arbitrary :
    ∃ f : ℕ → (ℕ → (ℕ → Bool)) → unitInterval,
      ∀ (N : InfSubNat) (P : ℕ → Set (ℕ → Bool)),
        (∀ m : ℕ, Perfect (P m) ∧ (P m).Nonempty) →
        ∃ x ∈ Set.univ.pi P,
          (¬ ∃ c : ℝ, Tendsto (fun k ↦ (f (N.enum k) x : ℝ)) atTop (𝓝 c)) ∧
          ¬ ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
             (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  classical
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (ℕ → Bool)
  obtain ⟨B, hB⟩ := exists_isBernsteinSet (ℕ → Bool)
  refine ⟨fun n x ↦ if x n ∈ B then 1 else 0, fun N P hP ↦ ?_⟩
  choose yIn hyIn using fun m ↦ hB.inter_perfect_nonempty (hP m).1 (hP m).2
  choose yOut hyOut using fun m ↦ hB.inter_compl_perfect_nonempty (hP m).1 (hP m).2
  let x : ℕ → (ℕ → Bool) := fun m ↦
    if hm : ∃ k : ℕ, N.enum k = m then
      if hm.choose % 2 = 0 then yIn m else yOut m
    else yIn m
  have hxP : x ∈ Set.univ.pi P := by
    intro m _
    dsimp only [x]
    split_ifs with hm hmod
    · exact (hyIn m).1
    · exact (hyOut m).1
    · exact (hyIn m).1
  have hx_even : ∀ k : ℕ, x (N.enum (2 * k)) ∈ B := by
    intro k
    have hex : ∃ j : ℕ, N.enum j = N.enum (2 * k) := ⟨2 * k, rfl⟩
    have hchoose : hex.choose = 2 * k := N.enum_injective hex.choose_spec
    simp only [x, hex, ↓reduceDIte, hchoose, Nat.mul_mod_right, ↓reduceIte]
    exact (hyIn _).2
  have hx_odd : ∀ k : ℕ, x (N.enum (2 * k + 1)) ∉ B := by
    intro k
    have hex : ∃ j : ℕ, N.enum j = N.enum (2 * k + 1) := ⟨2 * k + 1, rfl⟩
    have hchoose : hex.choose = 2 * k + 1 := N.enum_injective hex.choose_spec
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    simp only [x, hex, ↓reduceDIte, hchoose, hmod, ↓reduceIte]
    exact (hyOut _).2
  refine ⟨x, hxP, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have heven : StrictMono (fun k : ℕ ↦ 2 * k) := fun a b (h : a < b) ↦ by dsimp only; omega
    have hodd : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun a b (h : a < b) ↦ by dsimp only; omega
    have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 c) := by
      have hsub := hc.comp heven.tendsto_atTop
      refine hsub.congr fun k ↦ ?_
      simp [Function.comp_apply, hx_even k]
    have hc0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 c) := by
      have hsub := hc.comp hodd.tendsto_atTop
      refine hsub.congr fun k ↦ ?_
      simp [Function.comp_apply, hx_odd k]
    have h1 : (1 : ℝ) = c := tendsto_nhds_unique tendsto_const_nhds hc1
    have h0 : (0 : ℝ) = c := tendsto_nhds_unique tendsto_const_nhds hc0
    linarith
  · rintro (hmono | hanti)
    · have h01 := hmono (show 0 ≤ 1 by omega)
      have hv0 : x (N.enum 0) ∈ B := by simpa using hx_even 0
      have hv1 : x (N.enum 1) ∉ B := by simpa using hx_odd 0
      simp only [hv0, hv1, ↓reduceIte] at h01
      exact absurd (Subtype.coe_le_coe.mpr h01) (by norm_num)
    · have h12 := hanti (show 1 ≤ 2 by omega)
      have hv1 : x (N.enum 1) ∉ B := by simpa using hx_odd 0
      have hv2 : x (N.enum 2) ∈ B := by simpa using hx_even 1
      simp only [hv1, hv2, ↓reduceIte] at h12
      exact absurd (Subtype.coe_le_coe.mpr h12) (by norm_num)

/-- Compactness of the codomain $[0, 1]$ cannot be dropped in Laver's theorem: the continuous
real-valued functions $f_n(x) = n$ diverge at every point along every infinite index set
$N \in [\mathbb{N}]^\infty$. -/
theorem exists_continuous_real_not_tendsto_perfectCube :
    ∃ f : ℕ → (ℕ → (ℕ → Bool)) → ℝ,
      (∀ n : ℕ, Continuous (f n)) ∧
      ∀ (N : InfSubNat) (P : ℕ → Set (ℕ → Bool)) (x : ℕ → (ℕ → Bool)),
        x ∈ Set.univ.pi P →
        ¬ ∃ c : ℝ, Tendsto (fun k ↦ f (N.enum k) x) atTop (𝓝 c) := by
  refine ⟨fun n _ ↦ (n : ℝ), fun _ ↦ continuous_const, fun N _ x _ ⟨c, hc⟩ ↦ ?_⟩
  have hlt : ∀ᶠ k : ℕ in atTop, ((N.enum k : ℕ) : ℝ) < c + 1 :=
    hc.eventually (gt_mem_nhds (lt_add_one c))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hlt
  let k₀ : ℕ := max K (Nat.ceil (c + 1))
  have hk_lt : ((N.enum k₀ : ℕ) : ℝ) < c + 1 := hK k₀ (le_max_left _ _)
  have hk_le : c + 1 ≤ (k₀ : ℝ) :=
    le_trans (Nat.le_ceil (c + 1)) (by exact_mod_cast le_max_right K (Nat.ceil (c + 1)))
  have henum_le : (k₀ : ℝ) ≤ ((N.enum k₀ : ℕ) : ℝ) := by exact_mod_cast N.le_enum k₀
  linarith

end BaseCaseAndSharpness

/-! ### Stagewise fusion of compact perfect cubes in comeagre subsets of Polish products -/

section ResidualCantorCube

private lemma perfect_image_of_continuous_injective {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {e : X → Y} (he_cont : Continuous e) (he_inj : Injective e)
    {C : Set X} (hC : Perfect C) : Perfect (e '' C) := by
  refine ⟨(hC.isClosed.isCompact.image he_cont).isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨x, hxC, rfl⟩ V hV
  have hpre : e ⁻¹' V ∈ 𝓝 x := he_cont.continuousAt.preimage_mem_nhds hV
  obtain ⟨x', ⟨hx'V, hx'C⟩, hx'ne⟩ := preperfect_iff_nhds.mp hC.preperfect x hxC (e ⁻¹' V) hpre
  exact ⟨e x', ⟨hx'V, Set.mem_image_of_mem e hx'C⟩, he_inj.ne hx'ne⟩

private def defaultLenList : (k : ℕ) → {l : List Bool // l.length = k}
  | k => ⟨List.replicate k false, List.length_replicate⟩

private def allLenLists : (k : ℕ) → List {l : List Bool // l.length = k}
  | 0 => [⟨[], rfl⟩]
  | k + 1 =>
    (allLenLists k).map (fun v ↦ ⟨false :: v.val, by simp [v.property]⟩) ++
      (allLenLists k).map (fun v ↦ ⟨true :: v.val, by simp [v.property]⟩)

private lemma mem_allLenLists : ∀ {k : ℕ} (v : {l : List Bool // l.length = k}),
    v ∈ allLenLists k
  | 0, ⟨[], _⟩ => by simp [allLenLists]
  | k + 1, ⟨b :: l, hl⟩ => by
    have hlen : l.length = k := by simpa using hl
    have hv : (⟨l, hlen⟩ : {l : List Bool // l.length = k}) ∈ allLenLists k :=
      mem_allLenLists _
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨l, hlen⟩, hv, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨l, hlen⟩, hv, rfl⟩)

private def boxesUpTo (n : ℕ) : ℕ → List (∀ m : ℕ, {l : List Bool // l.length = n - m})
  | 0 => [fun m ↦ defaultLenList (n - m)]
  | j + 1 =>
    (boxesUpTo n j).flatMap fun α ↦
      (allLenLists (n - j)).map fun v m ↦ if h : m = j then h ▸ v else α m

private lemma mem_boxesUpTo (n : ℕ) :
    ∀ (j : ℕ) (α : ∀ m : ℕ, {l : List Bool // l.length = n - m}),
      (∀ m : ℕ, j ≤ m → α m = defaultLenList (n - m)) → α ∈ boxesUpTo n j
  | 0, α, hα => by
    have heq : α = fun m ↦ defaultLenList (n - m) := funext fun m ↦ hα m (Nat.zero_le m)
    simp [boxesUpTo, heq]
  | j + 1, α, hα => by
    let α' : ∀ m : ℕ, {l : List Bool // l.length = n - m} :=
      fun m ↦ if m = j then defaultLenList (n - m) else α m
    have hα' : α' ∈ boxesUpTo n j := mem_boxesUpTo n j α' fun m hm ↦ by
      by_cases hmj : m = j
      · simp [α', hmj]
      · simp [α', hmj, hα m (by omega)]
    rw [boxesUpTo, List.mem_flatMap]
    refine ⟨α', hα', List.mem_map.mpr ⟨α j, mem_allLenLists (α j), ?_⟩⟩
    funext m
    by_cases hmj : m = j
    · subst hmj; simp
    · simp [α', hmj]

private lemma mem_boxesUpTo_self (n : ℕ) (α : ∀ m : ℕ, {l : List Bool // l.length = n - m}) :
    α ∈ boxesUpTo n n :=
  mem_boxesUpTo n n α fun m hm ↦ by
    have hzero : n - m = 0 := Nat.sub_eq_zero_of_le hm
    apply Subtype.ext
    have hlen : (α m).val.length = 0 := (α m).property.trans hzero
    simp [defaultLenList, hzero, List.length_eq_zero_iff.mp hlen]

private structure FusionStage.{u} (Q : ℕ → Type u) [∀ m, TopologicalSpace (Q m)] (n : ℕ) where
  sets : ∀ m : ℕ, {l : List Bool // l.length = n - m} → Set (Q m)
  support : Finset ℕ
  isOpen_sets : ∀ m v, IsOpen (sets m v)
  nonempty_sets : ∀ m v, (sets m v).Nonempty
  eq_univ_of_notMem : ∀ m ∉ support, ∀ v, sets m v = Set.univ

private def initFusionStage.{u} (Q : ℕ → Type u) [∀ m, TopologicalSpace (Q m)]
    [∀ m, Nonempty (Q m)] : FusionStage Q 0 where
  sets _ _ := Set.univ
  support := ∅
  isOpen_sets _ _ := isOpen_univ
  nonempty_sets _ _ := Set.univ_nonempty
  eq_univ_of_notMem _ _ _ := rfl

private lemma exists_refineBox.{u} {Q : ℕ → Type u} [∀ m, TopologicalSpace (Q m)]
    {n : ℕ} (S : FusionStage Q n) (α : ∀ m : ℕ, {l : List Bool // l.length = n - m})
    {D : Set (∀ m : ℕ, Q m)} (hDo : IsOpen D) (hDd : Dense D) :
    ∃ S' : FusionStage Q n,
      (∀ m v, S'.sets m v ⊆ S.sets m v) ∧
      Set.univ.pi (fun m ↦ S'.sets m (α m)) ⊆ D := by
  classical
  let box : Set (∀ m : ℕ, Q m) := (S.support : Set ℕ).pi (fun m ↦ S.sets m (α m))
  have hbox_open : IsOpen box :=
    isOpen_set_pi S.support.finite_toSet fun m _ ↦ S.isOpen_sets m (α m)
  have hbox_ne : box.Nonempty :=
    ⟨fun m ↦ (S.nonempty_sets m (α m)).some, fun m _ ↦ (S.nonempty_sets m (α m)).some_mem⟩
  obtain ⟨p, hp_box, hp_D⟩ := hDd.inter_open_nonempty box hbox_open hbox_ne
  have hp_mem : ∀ m : ℕ, p m ∈ S.sets m (α m) := fun m ↦ by
    by_cases hm : m ∈ S.support
    · exact hp_box m hm
    · rw [S.eq_univ_of_notMem m hm (α m)]; exact Set.mem_univ _
  have hD_nhds : D ∈ 𝓝 p := hDo.mem_nhds hp_D
  rw [nhds_pi, Filter.mem_pi'] at hD_nhds
  obtain ⟨J, U, hU_nhds, hJU⟩ := hD_nhds
  refine ⟨{
    sets := fun m v ↦
      if m ∈ J ∧ v = α m then interior (U m) ∩ S.sets m (α m) else S.sets m v
    support := S.support ∪ J
    isOpen_sets := fun m v ↦ by
      split_ifs
      · exact isOpen_interior.inter (S.isOpen_sets m (α m))
      · exact S.isOpen_sets m v
    nonempty_sets := fun m v ↦ by
      split_ifs
      · exact ⟨p m, mem_interior_iff_mem_nhds.mpr (hU_nhds m), hp_mem m⟩
      · exact S.nonempty_sets m v
    eq_univ_of_notMem := fun m hm v ↦ by
      have hmS : m ∉ S.support := fun h ↦ hm (Finset.mem_union_left _ h)
      have hmJ : m ∉ J := fun h ↦ hm (Finset.mem_union_right _ h)
      simp [hmJ, S.eq_univ_of_notMem m hmS v]
  }, ?_, ?_⟩
  · intro m v
    dsimp only
    split_ifs with h
    · exact h.2 ▸ Set.inter_subset_right
    · exact Subset.rfl
  · intro x hx
    apply hJU
    intro m hmJ
    have hxm := hx m (Set.mem_univ m)
    dsimp only at hxm
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmJ, rfl⟩ h] at hxm
    exact interior_subset hxm.1

private noncomputable def refineBoxList.{u} {Q : ℕ → Type u} [∀ m, TopologicalSpace (Q m)]
    {n : ℕ} {D : Set (∀ m : ℕ, Q m)} (hDo : IsOpen D) (hDd : Dense D) :
    FusionStage Q n → List (∀ m : ℕ, {l : List Bool // l.length = n - m}) → FusionStage Q n
  | S, [] => S
  | S, α :: L =>
    refineBoxList hDo hDd (exists_refineBox S α hDo hDd).choose L

private lemma refineBoxList_subset.{u} {Q : ℕ → Type u} [∀ m, TopologicalSpace (Q m)]
    {n : ℕ} {D : Set (∀ m : ℕ, Q m)} (hDo : IsOpen D) (hDd : Dense D) :
    ∀ (S : FusionStage Q n) (L : List (∀ m : ℕ, {l : List Bool // l.length = n - m}))
      (m : ℕ) (v : {l : List Bool // l.length = n - m}),
      (refineBoxList hDo hDd S L).sets m v ⊆ S.sets m v
  | _, [], _, _ => Subset.rfl
  | S, α :: L, m, v =>
    (refineBoxList_subset hDo hDd _ L m v).trans
      ((exists_refineBox S α hDo hDd).choose_spec.1 m v)

private lemma refineBoxList_pi_subset.{u} {Q : ℕ → Type u} [∀ m, TopologicalSpace (Q m)]
    {n : ℕ} {D : Set (∀ m : ℕ, Q m)} (hDo : IsOpen D) (hDd : Dense D) :
    ∀ (S : FusionStage Q n) (L : List (∀ m : ℕ, {l : List Bool // l.length = n - m})),
      ∀ α ∈ L, Set.univ.pi (fun m ↦ (refineBoxList hDo hDd S L).sets m (α m)) ⊆ D
  | _, [], _, hmem => by cases hmem
  | S, α :: L, β, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hβL
    · intro x hx
      apply (exists_refineBox S β hDo hDd).choose_spec.2
      intro m hm
      exact refineBoxList_subset hDo hDd _ L m (β m) (hx m hm)
    · exact refineBoxList_pi_subset hDo hDd _ L β hβL

private lemma half_pow_pos (k : ℕ) : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ k :=
  ENNReal.pow_pos (by simp) k

private noncomputable def splitChildren.{u} {Q : ℕ → Type u} [∀ m, MetricSpace (Q m)]
    [∀ m, PerfectSpace (Q m)] {n : ℕ} (R : FusionStage Q n) (m : ℕ)
    (v : {l : List Bool // l.length = n - m}) : Bool → Set (Q m) :=
  ((R.isOpen_sets m v).exists_disjoint_closure_subset
    (R.nonempty_sets m v) (half_pow_pos ((n - m) + 1))).choose

private lemma splitChildren_spec.{u} {Q : ℕ → Type u} [∀ m, MetricSpace (Q m)]
    [∀ m, PerfectSpace (Q m)] {n : ℕ} (R : FusionStage Q n) (m : ℕ)
    (v : {l : List Bool // l.length = n - m}) :
    (∀ b, IsOpen (splitChildren R m v b)) ∧
      (∀ b, (splitChildren R m v b).Nonempty) ∧
      (∀ b, closure (splitChildren R m v b) ⊆ R.sets m v) ∧
      (∀ b, Metric.ediam (splitChildren R m v b) ≤ (1 / 2 : ℝ≥0∞) ^ ((n - m) + 1)) ∧
      Disjoint (splitChildren R m v false) (splitChildren R m v true) :=
  ((R.isOpen_sets m v).exists_disjoint_closure_subset
    (R.nonempty_sets m v) (half_pow_pos ((n - m) + 1))).choose_spec

private noncomputable def splitFusionStage.{u} {Q : ℕ → Type u} [∀ m, MetricSpace (Q m)]
    [∀ m, PerfectSpace (Q m)] {n : ℕ} (R : FusionStage Q n) : FusionStage Q (n + 1) where
  sets m w :=
    if hm : m ≤ n then
      have hne : w.val ≠ [] := by
        intro hnil
        have hw := w.property
        simp [hnil] at hw
        omega
      splitChildren R m ⟨w.val.tail, by have hw := w.property; simp; omega⟩ (w.val.head hne)
    else
      R.sets m ⟨[], (Nat.sub_eq_zero_of_le (by omega)).symm⟩
  support := R.support ∪ Finset.range (n + 1)
  isOpen_sets m w := by
    dsimp only
    split_ifs with hm
    · exact (splitChildren_spec R m _).1 _
    · exact R.isOpen_sets m _
  nonempty_sets m w := by
    dsimp only
    split_ifs with hm
    · exact (splitChildren_spec R m _).2.1 _
    · exact R.nonempty_sets m _
  eq_univ_of_notMem m hm w := by
    have hmR : m ∉ R.support := fun h ↦ hm (Finset.mem_union_left _ h)
    have hmn : ¬ m ≤ n := fun h ↦
      hm (Finset.mem_union_right _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
    simp only [hmn, ↓reduceDIte]
    exact R.eq_univ_of_notMem m hmR _

private lemma splitFusionStage_cons.{u} {Q : ℕ → Type u} [∀ m, MetricSpace (Q m)]
    [∀ m, PerfectSpace (Q m)] {n m : ℕ} (R : FusionStage Q n) (hm : m ≤ n)
    (l : List Bool) (hl : l.length = n - m) (b : Bool)
    (hbl : (b :: l).length = (n + 1) - m) :
    (splitFusionStage R).sets m ⟨b :: l, hbl⟩ = splitChildren R m ⟨l, hl⟩ b := by
  simp [splitFusionStage, hm]

private lemma splitFusionStage_gt.{u} {Q : ℕ → Type u} [∀ m, MetricSpace (Q m)]
    [∀ m, PerfectSpace (Q m)] {n m : ℕ} (R : FusionStage Q n) (hm : n < m)
    (w : {l : List Bool // l.length = (n + 1) - m}) :
    (splitFusionStage R).sets m w = R.sets m ⟨[], (Nat.sub_eq_zero_of_le hm.le).symm⟩ := by
  have hnot : ¬ m ≤ n := by omega
  simp [splitFusionStage, hnot]

private lemma exists_dense_open_seq_of_mem_residual {X : Type*} [TopologicalSpace X]
    {G : Set X} (hG : G ∈ residual X) :
    ∃ D : ℕ → Set X, (∀ n : ℕ, IsOpen (D n)) ∧ (∀ n : ℕ, Dense (D n)) ∧ (⋂ n : ℕ, D n) ⊆ G := by
  obtain ⟨S, hSo, hSd, hSc, hSG⟩ := mem_residual_iff.mp hG
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, fun _ ↦ dense_univ, by simpa using hSG⟩
  · obtain ⟨D, rfl⟩ := hSc.exists_eq_range hSne
    refine ⟨D, fun n ↦ hSo _ ⟨n, rfl⟩, fun n ↦ hSd _ ⟨n, rfl⟩, ?_⟩
    rwa [Set.sInter_range] at hSG

/-- In any countable product of nonempty perfect Polish spaces $\prod_{m \in \mathbb{N}} Q_m$,
every comeagre subset $G \in \mathrm{residual}\bigl(\prod_{m \in \mathbb{N}} Q_m\bigr)$ contains a
compact perfect Cantor cube $\prod_{m \in \mathbb{N}} \mathrm{range}(e_m)$ parametrized by
coordinatewise continuous injections $e_m : (\mathbb{N} \to \mathrm{Bool}) \to Q_m$. -/
theorem exists_cantorCube_subset_of_mem_residual.{u}
    {Q : ℕ → Type u} [∀ m, TopologicalSpace (Q m)] [∀ m, PolishSpace (Q m)]
    [∀ m, PerfectSpace (Q m)] [∀ m, Nonempty (Q m)]
    {G : Set (∀ m : ℕ, Q m)} (hG : G ∈ residual (∀ m : ℕ, Q m)) :
    ∃ e : ∀ m : ℕ, (ℕ → Bool) → Q m,
      (∀ m : ℕ, Continuous (e m) ∧ Injective (e m)) ∧
      (∀ m : ℕ, IsCompact (Set.range (e m)) ∧ Perfect (Set.range (e m)) ∧
        (Set.range (e m)).Nonempty) ∧
      Set.univ.pi (fun m ↦ Set.range (e m)) ⊆ G := by
  let _ := fun m ↦ TopologicalSpace.upgradeIsCompletelyMetrizable (Q m)
  obtain ⟨D, hDo, hDd, hDG⟩ := exists_dense_open_seq_of_mem_residual hG
  let refinedAt : ∀ n : ℕ, FusionStage Q n → FusionStage Q n :=
    fun n st ↦ refineBoxList (hDo n) (hDd n) st (boxesUpTo n n)
  let stage : ∀ n : ℕ, FusionStage Q n :=
    Nat.rec (initFusionStage Q) (fun n st ↦ splitFusionStage (refinedAt n st))
  have hstage_succ : ∀ n : ℕ, stage (n + 1) = splitFusionStage (refinedAt n (stage n)) :=
    fun _ ↦ rfl
  have hstage_congr : ∀ {s₁ s₂ m : ℕ} (hs : s₁ = s₂) (l : List Bool)
      (h₁ : l.length = s₁ - m),
      (stage s₁).sets m ⟨l, h₁⟩ = (stage s₂).sets m ⟨l, hs ▸ h₁⟩ := by
    intro s₁ s₂ _ hs _ _
    subst hs
    rfl
  let A : ∀ m : ℕ, List Bool → Set (Q m) :=
    fun m l ↦ (stage (m + l.length)).sets m ⟨l, (Nat.add_sub_cancel_left m l.length).symm⟩
  have hA_cons_spec : ∀ (m : ℕ) (l : List Bool) (b : Bool),
      A m (b :: l) =
        splitChildren (refinedAt (m + l.length) (stage (m + l.length))) m
          ⟨l, (Nat.add_sub_cancel_left m l.length).symm⟩ b := by
    intro m l b
    let n := m + l.length
    have h1 : A m (b :: l) = (stage (n + 1)).sets m ⟨b :: l, by simp [n]; omega⟩ := rfl
    rw [h1, hstage_succ n]
    exact splitFusionStage_cons (refinedAt n (stage n)) (Nat.le_add_right m l.length) l
      (Nat.add_sub_cancel_left m l.length).symm b (by simp [n]; omega)
  have hanti : ∀ m : ℕ, CantorScheme.ClosureAntitone (A m) := by
    intro m l b
    let n := m + l.length
    let v : {w : List Bool // w.length = n - m} :=
      ⟨l, (Nat.add_sub_cancel_left m l.length).symm⟩
    rw [hA_cons_spec m l b]
    exact ((splitChildren_spec (refinedAt n (stage n)) m v).2.2.1 b).trans
      (refineBoxList_subset (hDo n) (hDd n) (stage n) _ m v)
  have hdisj : ∀ m : ℕ, CantorScheme.Disjoint (A m) := by
    rintro m l (_ | _) (_ | _) hne
    · exact absurd rfl hne
    · rw [hA_cons_spec m l false, hA_cons_spec m l true]
      exact (splitChildren_spec (refinedAt (m + l.length) (stage (m + l.length))) m _).2.2.2.2
    · rw [hA_cons_spec m l true, hA_cons_spec m l false]
      exact (splitChildren_spec (refinedAt (m + l.length) (stage (m + l.length))) m _).2.2.2.2.symm
    · exact absurd rfl hne
  have hdiam : ∀ m : ℕ, CantorScheme.VanishingDiam (A m) := by
    intro m z
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Filter.Eventually.of_forall (fun _ ↦ zero_le)) ?_
    rw [Filter.eventually_atTop]
    refine ⟨1, fun k hk ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    have hres : PiNat.res z (j + 1) = z j :: PiNat.res z j := rfl
    rw [hres, hA_cons_spec m (PiNat.res z j) (z j)]
    have hlen : (PiNat.res z j).length = j := PiNat.res_length z j
    have hspec := (splitChildren_spec (refinedAt (m + (PiNat.res z j).length)
      (stage (m + (PiNat.res z j).length))) m
      ⟨PiNat.res z j, (Nat.add_sub_cancel_left m _).symm⟩).2.2.2.1 (z j)
    have heq_exp : (m + (PiNat.res z j).length - m) + 1 = j + 1 := by omega
    rwa [heq_exp] at hspec
  have hneA : ∀ (m : ℕ) (l : List Bool), (A m l).Nonempty :=
    fun m l ↦ (stage (m + l.length)).nonempty_sets m _
  have hdom : ∀ (m : ℕ) (z : ℕ → Bool), z ∈ (CantorScheme.inducedMap (A m)).1 := by
    intro m z
    rw [(hanti m).map_of_vanishingDiam (hdiam m) (hneA m)]
    exact Set.mem_univ z
  let e : ∀ m : ℕ, (ℕ → Bool) → Q m :=
    fun m z ↦ (CantorScheme.inducedMap (A m)).2 ⟨z, hdom m z⟩
  have he_cont : ∀ m : ℕ, Continuous (e m) := fun m ↦
    (hdiam m).map_continuous.comp (continuous_id.subtype_mk fun z ↦ hdom m z)
  have he_inj : ∀ m : ℕ, Injective (e m) := fun m z₁ z₂ hz ↦ by
    have h := (hdisj m).map_injective hz
    exact congrArg Subtype.val h
  have hstage_le_mono : ∀ {m r : ℕ} (hrm : r ≤ m),
      (stage m).sets m ⟨[], (Nat.sub_self m).symm⟩ ⊆
        (stage r).sets m ⟨[], (Nat.sub_eq_zero_of_le hrm).symm⟩ := by
    intro m r hrm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrm
    induction d generalizing r with
    | zero =>
      have hrm_eq : m = r := by omega
      subst hrm_eq
      exact Subset.rfl
    | succ d ih =>
      have hr1 : r + 1 ≤ m := by omega
      refine (ih hr1 (by omega)).trans ?_
      have hlt : r < m := by omega
      rw [hstage_succ r, splitFusionStage_gt (refinedAt r (stage r)) hlt]
      exact refineBoxList_subset (hDo r) (hDd r) (stage r) _ m _
  have he_mem_stage : ∀ (s m : ℕ) (z : ℕ → Bool),
      e m z ∈ (stage s).sets m ⟨PiNat.res z (s - m), PiNat.res_length z (s - m)⟩ := by
    intro s m z
    by_cases hms : m ≤ s
    · have hmem : e m z ∈ A m (PiNat.res z (s - m)) :=
        CantorScheme.map_mem ⟨z, hdom m z⟩ (s - m)
      dsimp only [A] at hmem
      have hs_eq : m + (PiNat.res z (s - m)).length = s := by
        rw [PiNat.res_length]
        exact Nat.add_sub_of_le hms
      rwa [hstage_congr hs_eq (PiNat.res z (s - m)) _] at hmem
    · have hlt : s < m := by omega
      have hzero : s - m = 0 := Nat.sub_eq_zero_of_le hlt.le
      have hmem0 : e m z ∈ A m [] := CantorScheme.map_mem ⟨z, hdom m z⟩ 0
      have hsub := hstage_le_mono hlt.le hmem0
      have hv_eq : (⟨PiNat.res z (s - m), PiNat.res_length z (s - m)⟩ :
          {l : List Bool // l.length = s - m}) = ⟨[], hzero.symm⟩ := by
        apply Subtype.ext
        simp [hzero]
      rwa [hv_eq]
  have he_mem_D : ∀ (n : ℕ) (z : ℕ → (ℕ → Bool)), (fun m ↦ e m (z m)) ∈ D n := by
    intro n z
    let α : ∀ m : ℕ, {l : List Bool // l.length = n - m} :=
      fun m ↦ ⟨PiNat.res (z m) (n - m), PiNat.res_length (z m) (n - m)⟩
    apply refineBoxList_pi_subset (hDo n) (hDd n) (stage n) (boxesUpTo n n) α
      (mem_boxesUpTo_self n α)
    intro m _
    dsimp only
    have hmem1 := he_mem_stage (n + 1) m (z m)
    rw [hstage_succ n] at hmem1
    by_cases hmn : m ≤ n
    · have hsub_succ : (n + 1) - m = (n - m) + 1 := by omega
      have hres_eq : (⟨PiNat.res (z m) ((n + 1) - m), PiNat.res_length (z m) ((n + 1) - m)⟩ :
          {l : List Bool // l.length = (n + 1) - m}) =
          ⟨z m (n - m) :: PiNat.res (z m) (n - m), by simp [PiNat.res_length]; omega⟩ := by
        apply Subtype.ext
        simp [hsub_succ]
      rw [hres_eq, splitFusionStage_cons (refinedAt n (stage n)) hmn
        (PiNat.res (z m) (n - m)) (PiNat.res_length _ _) (z m (n - m))] at hmem1
      exact (splitChildren_spec (refinedAt n (stage n)) m (α m)).2.2.1
        (z m (n - m)) (subset_closure hmem1)
    · have hlt : n < m := by omega
      rw [splitFusionStage_gt (refinedAt n (stage n)) hlt] at hmem1
      have hα_eq : α m = ⟨[], (Nat.sub_eq_zero_of_le hlt.le).symm⟩ := by
        apply Subtype.ext
        have hz0 : n - m = 0 := Nat.sub_eq_zero_of_le hlt.le
        simp [α, hz0]
      rwa [hα_eq]
  refine ⟨e, fun m ↦ ⟨he_cont m, he_inj m⟩, fun m ↦ ?_, ?_⟩
  · refine ⟨isCompact_range (he_cont m), ?_, Set.range_nonempty (e m)⟩
    rw [← Set.image_univ]
    exact perfect_image_of_continuous_injective (he_cont m) (he_inj m)
      (PerfectSpace.univ_perfect (α := ℕ → Bool))
  · intro x hx
    have hex : ∃ z : ℕ → (ℕ → Bool), (fun m ↦ e m (z m)) = x := by
      choose z hz using fun m ↦ hx m (Set.mem_univ m)
      exact ⟨z, funext hz⟩
    obtain ⟨z, rfl⟩ := hex
    exact hDG (Set.mem_iInter.mpr fun n ↦ he_mem_D n z)

end ResidualCantorCube

/-! ### Laver's infinite-product convergence theorem and Polish corollaries -/

section LaverTheoremAndCorollaries

private lemma eq_of_dist_lt_half_sign {a b : unitInterval}
    (ha : (a : ℝ) = 0 ∨ (a : ℝ) = 1 / 2 ∨ (a : ℝ) = 1)
    (hb : (b : ℝ) = 0 ∨ (b : ℝ) = 1 / 2 ∨ (b : ℝ) = 1)
    (hdist : dist (a : ℝ) (b : ℝ) < 1 / 2) : a = b := by
  apply Subtype.ext
  rw [Real.dist_eq] at hdist
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hdist ⊢
  all_goals norm_num at hdist

/-- **Laver's Infinite-Product Convergence Theorem** (R. Laver, *Products of infinitely many
perfect trees*, J. London Math. Soc. (2) 29 (1984), no. 3, 385–396): for every sequence of
continuous functions $f_n : (\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})) \to [0, 1]$, there
exist an infinite subset $N \in [\mathbb{N}]^\infty$, nonempty perfect subsets $P_m \subseteq
\mathbb{N} \to \mathrm{Bool}$, and a map $g : (\mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})) \to
[0, 1]$ continuous on $\prod_{m \in \mathbb{N}} P_m$ such that $(f_{N(k)})_{k \in \mathbb{N}}$
converges uniformly to $g$ on $\prod_{m \in \mathbb{N}} P_m$ and is globally nondecreasing or
globally nonincreasing on $\prod_{m \in \mathbb{N}} P_m$. -/
theorem laver_continuous (f : ℕ → (ℕ → (ℕ → Bool)) → unitInterval)
    (hf : ∀ n : ℕ, Continuous (f n)) :
    ∃ (N : InfSubNat) (P : ℕ → Set (ℕ → Bool))
      (g : (ℕ → (ℕ → Bool)) → unitInterval),
      (∀ m : ℕ, Perfect (P m) ∧ (P m).Nonempty) ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  classical
  obtain ⟨N₀, e₀, g₀, he₀, hg₀, hunif₀⟩ :=
    PaperLib.SetTheory.Descriptive.laver_uniform_convergence f hf
  let Φ₀ : (ℕ → (ℕ → Bool)) → (ℕ → (ℕ → Bool)) := fun z m ↦ e₀ m (z m)
  have hΦ₀_cont : Continuous Φ₀ := continuous_pi fun m ↦ (he₀ m).1.comp (continuous_apply m)
  let f' : ℕ → (ℕ → (ℕ → Bool)) → unitInterval := fun k z ↦ f (N₀.enum k) (Φ₀ z)
  have hf'_cont : ∀ k : ℕ, Continuous (f' k) := fun k ↦ (hf (N₀.enum k)).comp hΦ₀_cont
  let D : ℕ → Set (ℕ → (ℕ → Bool)) := fun k ↦
    {z | f' k z < g₀ z} ∪ {z | g₀ z < f' k z} ∪ interior {z | f' k z = g₀ z}
  have hD_open : ∀ k : ℕ, IsOpen (D k) := fun k ↦
    ((isOpen_lt (hf'_cont k) hg₀).union (isOpen_lt hg₀ (hf'_cont k))).union isOpen_interior
  have hD_dense : ∀ k : ℕ, Dense (D k) := fun k ↦ dense_iff_inter_open.mpr fun U hU hUne ↦ by
    by_cases hsub : U ⊆ {z | f' k z = g₀ z}
    · obtain ⟨z, hzU⟩ := hUne
      exact ⟨z, hzU, Or.inr (mem_interior.mpr ⟨U, hsub, hU, hzU⟩)⟩
    · obtain ⟨z, hzU, hzne⟩ := Set.not_subset.mp hsub
      rcases lt_or_gt_of_ne hzne with hlt | hgt
      · exact ⟨z, hzU, Or.inl (Or.inl hlt)⟩
      · exact ⟨z, hzU, Or.inl (Or.inr hgt)⟩
  have hInter_res : (⋂ k : ℕ, D k) ∈ residual (ℕ → (ℕ → Bool)) :=
    countable_iInter_mem.mpr fun k ↦
      mem_residual.mpr ⟨D k, subset_rfl, (hD_open k).isGδ, hD_dense k⟩
  obtain ⟨e₁, he₁, -, he₁_sub⟩ :=
    exists_cantorCube_subset_of_mem_residual (Q := fun _ : ℕ ↦ (ℕ → Bool)) hInter_res
  let Φ₁ : (ℕ → (ℕ → Bool)) → (ℕ → (ℕ → Bool)) := fun z m ↦ e₁ m (z m)
  have hΦ₁_cont : Continuous Φ₁ := continuous_pi fun m ↦ (he₁ m).1.comp (continuous_apply m)
  have hΦ₁_D : ∀ k z, Φ₁ z ∈ D k := fun k z ↦
    Set.mem_iInter.mp (he₁_sub fun m _ ↦ Set.mem_range_self (z m)) k
  let f'' : ℕ → (ℕ → (ℕ → Bool)) → unitInterval := fun k z ↦ f' k (Φ₁ z)
  let g₁ : (ℕ → (ℕ → Bool)) → unitInterval := fun z ↦ g₀ (Φ₁ z)
  have hf''_cont : ∀ k : ℕ, Continuous (f'' k) := fun k ↦ (hf'_cont k).comp hΦ₁_cont
  have hg₁_cont : Continuous g₁ := hg₀.comp hΦ₁_cont
  let halfU : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let h : ℕ → (ℕ → (ℕ → Bool)) → unitInterval := fun k z ↦
    if f'' k z < g₁ z then 0 else if g₁ z < f'' k z then 1 else halfU
  have hh_vals : ∀ k z, (h k z : ℝ) = 0 ∨ (h k z : ℝ) = 1 / 2 ∨ (h k z : ℝ) = 1 := fun k z ↦ by
    dsimp only [h]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have hh_cont : ∀ k : ℕ, Continuous (h k) := fun k ↦ continuous_iff_continuousAt.mpr fun z ↦ by
    rcases hΦ₁_D k z with (hlt | hgt) | hint
    · have hU : {w | f'' k w < g₁ w} ∈ 𝓝 z :=
        (isOpen_lt (hf''_cont k) hg₁_cont).mem_nhds hlt
      refine (continuousAt_const (y := (0 : unitInterval))).congr ?_
      filter_upwards [hU] with w hw
      simp [h, hw]
    · have hU : {w | g₁ w < f'' k w} ∈ 𝓝 z :=
        (isOpen_lt hg₁_cont (hf''_cont k)).mem_nhds hgt
      refine (continuousAt_const (y := (1 : unitInterval))).congr ?_
      filter_upwards [hU] with w hw
      have hnot : ¬ f'' k w < g₁ w := not_lt.mpr hw.le
      simp [h, hnot, hw]
    · have hU : Φ₁ ⁻¹' interior {x | f' k x = g₀ x} ∈ 𝓝 z :=
        (isOpen_interior.preimage hΦ₁_cont).mem_nhds hint
      refine (continuousAt_const (y := halfU)).congr ?_
      filter_upwards [hU] with w hw
      have heq : f'' k w = g₁ w := interior_subset hw
      simp [h, heq]
  obtain ⟨N₁, e₂, hLim, he₂, -, hunif_h⟩ :=
    PaperLib.SetTheory.Descriptive.laver_uniform_convergence h hh_cont
  let Φ₂ : (ℕ → (ℕ → Bool)) → (ℕ → (ℕ → Bool)) := fun z m ↦ e₂ m (z m)
  have hΦ₂_cont : Continuous Φ₂ := continuous_pi fun m ↦ (he₂ m).1.comp (continuous_apply m)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp hunif_h (1 / 4) (by norm_num))
  have hh_const_k : ∀ k ≥ K₀, ∀ z, h (N₁.enum k) (Φ₂ z) = h (N₁.enum K₀) (Φ₂ z) := by
    intro k hk z
    refine eq_of_dist_lt_half_sign (hh_vals _ _) (hh_vals _ _) ?_
    have h1 : dist (hLim z : ℝ) (h (N₁.enum k) (Φ₂ z) : ℝ) < 1 / 4 := hK₀ k hk z
    have h2 : dist (hLim z : ℝ) (h (N₁.enum K₀) (Φ₂ z) : ℝ) < 1 / 4 := hK₀ K₀ le_rfl z
    rw [dist_comm] at h1
    calc dist (h (N₁.enum k) (Φ₂ z) : ℝ) (h (N₁.enum K₀) (Φ₂ z) : ℝ)
        ≤ dist (h (N₁.enum k) (Φ₂ z) : ℝ) (hLim z : ℝ) +
          dist (hLim z : ℝ) (h (N₁.enum K₀) (Φ₂ z) : ℝ) := dist_triangle _ _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add h1 h2
      _ = 1 / 2 := by norm_num
  let z₀ : ℕ → (ℕ → Bool) := fun _ _ ↦ false
  have hpre0 : (fun z ↦ (h (N₁.enum K₀) (Φ₂ z) : ℝ)) ⁻¹'
      Metric.ball (h (N₁.enum K₀) (Φ₂ z₀) : ℝ) (1 / 4) ∈ 𝓝 z₀ :=
    (continuous_subtypeVal.comp
      ((hh_cont (N₁.enum K₀)).comp hΦ₂_cont)).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ (by norm_num))
  rw [nhds_pi, Filter.mem_pi'] at hpre0
  obtain ⟨I, t, ht, hIt⟩ := hpre0
  have hcoord : ∀ m : ℕ, ∃ J : Finset ℕ, {w : ℕ → Bool | ∀ j ∈ J, w j = false} ⊆ t m := by
    intro m
    have htm := ht m
    rw [nhds_pi, Filter.mem_pi'] at htm
    obtain ⟨J, s, hs, hJs⟩ := htm
    refine ⟨J, fun w hw ↦ hJs fun j hj ↦ ?_⟩
    simpa [hw j hj] using mem_of_mem_nhds (hs j)
  choose J hJ using hcoord
  let F : Finset (ℕ × ℕ) := I.biUnion fun m ↦ (J m).image fun j ↦ (m, j)
  let C : ℕ → Set (ℕ → Bool) := fun m ↦ {w : ℕ → Bool | ∀ j : ℕ, (m, j) ∈ F → w j = false}
  have hC_perf : ∀ m : ℕ, Perfect (C m) := fun m ↦ perfect_cylinder_compl_finset F m
  have hC_ne : ∀ m : ℕ, (C m).Nonempty := fun m ↦ ⟨fun _ ↦ false, fun _ _ ↦ rfl⟩
  have hh_const_C : ∀ k ≥ K₀, ∀ z ∈ Set.univ.pi C,
      h (N₁.enum k) (Φ₂ z) = h (N₁.enum K₀) (Φ₂ z₀) := by
    intro k hk z hz
    rw [hh_const_k k hk z]
    refine eq_of_dist_lt_half_sign (hh_vals _ _) (hh_vals _ _) ?_
    have hz_ball : dist (h (N₁.enum K₀) (Φ₂ z) : ℝ) (h (N₁.enum K₀) (Φ₂ z₀) : ℝ) < 1 / 4 := by
      apply hIt
      intro m hmI
      apply hJ m
      intro j hjJ
      exact hz m (Set.mem_univ m) j
        (Finset.mem_biUnion.mpr ⟨m, hmI, Finset.mem_image.mpr ⟨j, hjJ, rfl⟩⟩)
    linarith
  let emb : ℕ → (ℕ → Bool) → (ℕ → Bool) := fun m ↦ e₀ m ∘ e₁ m ∘ e₂ m
  have hemb_cont : ∀ m : ℕ, Continuous (emb m) := fun m ↦
    (he₀ m).1.comp ((he₁ m).1.comp (he₂ m).1)
  have hemb_inj : ∀ m : ℕ, Injective (emb m) := fun m ↦
    (he₀ m).2.comp ((he₁ m).2.comp (he₂ m).2)
  let Φ : (ℕ → (ℕ → Bool)) → (ℕ → (ℕ → Bool)) := fun z m ↦ emb m (z m)
  have hΦ_eq : ∀ z, Φ z = Φ₀ (Φ₁ (Φ₂ z)) := fun _ ↦ rfl
  have hΦ_inj : Injective Φ := fun z₁ z₂ hEq ↦ funext fun m ↦ hemb_inj m (congrFun hEq m)
  let P : ℕ → Set (ℕ → Bool) := fun m ↦ emb m '' C m
  have hP_perf : ∀ m : ℕ, Perfect (P m) ∧ (P m).Nonempty := fun m ↦
    ⟨perfect_image_of_continuous_injective (hemb_cont m) (hemb_inj m) (hC_perf m),
      (hC_ne m).image (emb m)⟩
  have hP_image : ∀ x ∈ Set.univ.pi P, ∃ z ∈ Set.univ.pi C, Φ z = x := by
    intro x hx
    choose z hzC hzx using fun m ↦ hx m (Set.mem_univ m)
    exact ⟨z, fun m _ ↦ hzC m, funext hzx⟩
  let g : (ℕ → (ℕ → Bool)) → unitInterval := fun x ↦
    if hx : ∃ z : ℕ → (ℕ → Bool), Φ z = x then g₁ (Φ₂ hx.choose) else 0
  have hg_comp : ∀ z, g (Φ z) = g₁ (Φ₂ z) := fun z ↦ by
    have hex : ∃ w, Φ w = Φ z := ⟨z, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact congrArg (fun w ↦ g₁ (Φ₂ w)) (hΦ_inj hex.choose_spec)
  have hunif_N₁ : TendstoUniformlyOn (fun k x ↦ (f (N₀.enum (N₁.enum k)) x : ℝ))
      (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 := N₁.strictMono_enum.tendsto_atTop.eventually
      (Metric.tendstoUniformly_iff.mp hunif₀ ε hε)
    filter_upwards [h0] with k hk x hx
    obtain ⟨z, -, rfl⟩ := hP_image x hx
    rw [hg_comp z]
    exact hk (Φ₁ (Φ₂ z))
  have hg_cont : ContinuousOn g (Set.univ.pi P) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine hunif_N₁.continuousOn (Filter.Eventually.of_forall fun k ↦ ?_).frequently
    exact (continuous_subtypeVal.comp (hf (N₀.enum (N₁.enum k)))).continuousOn
  have hP_compact : IsCompact (Set.univ.pi P) :=
    isCompact_univ_pi fun m ↦ (hP_perf m).1.isClosed.isCompact
  have hP_ne : (Set.univ.pi P).Nonempty := ⟨Φ z₀, fun m _ ↦ ⟨z₀ m, fun _ _ ↦ rfl, rfl⟩⟩
  have hthin : ∀ (u : ℕ → ℕ), StrictMono u →
      TendstoUniformlyOn (fun k x ↦ (f (N₀.enum (N₁.enum (u k))) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) := fun u hu ↦ by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_N₁ ⊢
    intro ε hε
    exact hu.tendsto_atTop.eventually (hunif_N₁ ε hε)
  have hf_eq : ∀ k z, f (N₀.enum k) (Φ z) = f'' k (Φ₂ z) := fun _ _ ↦ rfl
  by_cases hlt0 : f'' (N₁.enum K₀) (Φ₂ z₀) < g₁ (Φ₂ z₀)
  · have hstrict_lt : ∀ k ≥ K₀, ∀ x ∈ Set.univ.pi P, f (N₀.enum (N₁.enum k)) x < g x := by
      intro k hk x hx
      obtain ⟨z, hzC, rfl⟩ := hP_image x hx
      rw [hf_eq, hg_comp z]
      have hval := hh_const_C k hk z hzC
      have h0 : h (N₁.enum K₀) (Φ₂ z₀) = 0 := by simp [h, hlt0]
      rw [h0] at hval
      dsimp only [h] at hval
      split_ifs at hval with h1' h2'
      · exact h1'
      · exact absurd (congrArg Subtype.val hval) (by norm_num)
      · exact absurd (congrArg Subtype.val hval) (by norm_num [halfU])
    have hstep : ∀ k : ℕ, K₀ ≤ k → ∃ j : ℕ, k < j ∧
        ∀ x ∈ Set.univ.pi P, f (N₀.enum (N₁.enum k)) x ≤ f (N₀.enum (N₁.enum j)) x := by
      intro k hk
      let diff : (ℕ → (ℕ → Bool)) → ℝ := fun x ↦ (g x : ℝ) - (f (N₀.enum (N₁.enum k)) x : ℝ)
      have hdiff_cont : ContinuousOn diff (Set.univ.pi P) :=
        (continuous_subtypeVal.comp_continuousOn hg_cont).sub
          (continuous_subtypeVal.comp (hf (N₀.enum (N₁.enum k)))).continuousOn
      obtain ⟨x₀, hx₀P, hx₀_min⟩ := hP_compact.exists_isMinOn hP_ne hdiff_cont
      have hδ : 0 < diff x₀ := sub_pos.mpr (hstrict_lt k hk x₀ hx₀P)
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hunif_N₁ (diff x₀) hδ)
      refine ⟨max J (k + 1), lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _), fun x hx ↦ ?_⟩
      have hdist : dist (g x : ℝ) (f (N₀.enum (N₁.enum (max J (k + 1)))) x : ℝ) < diff x₀ :=
        hJ (max J (k + 1)) (le_max_left _ _) x hx
      have hsub : (g x : ℝ) - (f (N₀.enum (N₁.enum (max J (k + 1)))) x : ℝ) < diff x₀ :=
        lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hdist)
      have hle_min : diff x₀ ≤ diff x := hx₀_min hx
      change (f (N₀.enum (N₁.enum k)) x : ℝ) ≤ (f (N₀.enum (N₁.enum (max J (k + 1)))) x : ℝ)
      dsimp only [diff] at hsub hle_min
      linarith
    let uSub : ℕ → {k : ℕ // K₀ ≤ k} :=
      Nat.rec (motive := fun _ ↦ {k : ℕ // K₀ ≤ k}) ⟨K₀, le_rfl⟩ fun _ cur ↦
        ⟨(hstep cur.val cur.property).choose, le_trans cur.property
            (hstep cur.val cur.property).choose_spec.1.le⟩
    let u : ℕ → ℕ := fun t ↦ (uSub t).val
    have hu_strict : StrictMono u := strictMono_nat_of_lt_succ fun t ↦
      (hstep (uSub t).val (uSub t).property).choose_spec.1
    have hN_strict : StrictMono (fun t ↦ N₀.enum (N₁.enum (u t))) :=
      N₀.strictMono_enum.comp (N₁.strictMono_enum.comp hu_strict)
    let N : InfSubNat := InfSubNat.ofStrictMono (fun t ↦ N₀.enum (N₁.enum (u t))) hN_strict
    have hN_eq : ∀ t, N.enum t = N₀.enum (N₁.enum (u t)) := fun t ↦
      congrFun (InfSubNat.enum_ofStrictMono _ hN_strict) t
    refine ⟨N, P, g, hP_perf, hg_cont, ?_, Or.inl fun k₁ k₂ hk x hx ↦ ?_⟩
    · simpa [hN_eq] using hthin u hu_strict
    · have hmon : Monotone (fun t ↦ f (N.enum t) x) := monotone_nat_of_le_succ fun t ↦ by
        rw [hN_eq t, hN_eq (t + 1)]
        exact (hstep (uSub t).val (uSub t).property).choose_spec.2 x hx
      exact hmon hk
  · by_cases hgt0 : g₁ (Φ₂ z₀) < f'' (N₁.enum K₀) (Φ₂ z₀)
    · have hstrict_gt : ∀ k ≥ K₀, ∀ x ∈ Set.univ.pi P, g x < f (N₀.enum (N₁.enum k)) x := by
        intro k hk x hx
        obtain ⟨z, hzC, rfl⟩ := hP_image x hx
        rw [hf_eq, hg_comp z]
        have hval := hh_const_C k hk z hzC
        have h1 : h (N₁.enum K₀) (Φ₂ z₀) = 1 := by simp [h, hlt0, hgt0]
        rw [h1] at hval
        dsimp only [h] at hval
        split_ifs at hval with h1' h2'
        · exact absurd (congrArg Subtype.val hval) (by norm_num)
        · exact h2'
        · exact absurd (congrArg Subtype.val hval) (by norm_num [halfU])
      have hstep : ∀ k : ℕ, K₀ ≤ k → ∃ j : ℕ, k < j ∧
          ∀ x ∈ Set.univ.pi P, f (N₀.enum (N₁.enum j)) x ≤ f (N₀.enum (N₁.enum k)) x := by
        intro k hk
        let diff : (ℕ → (ℕ → Bool)) → ℝ := fun x ↦ (f (N₀.enum (N₁.enum k)) x : ℝ) - (g x : ℝ)
        have hdiff_cont : ContinuousOn diff (Set.univ.pi P) :=
          (continuous_subtypeVal.comp (hf (N₀.enum (N₁.enum k)))).continuousOn.sub
            (continuous_subtypeVal.comp_continuousOn hg_cont)
        obtain ⟨x₀, hx₀P, hx₀_min⟩ := hP_compact.exists_isMinOn hP_ne hdiff_cont
        have hδ : 0 < diff x₀ := sub_pos.mpr (hstrict_gt k hk x₀ hx₀P)
        obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp hunif_N₁ (diff x₀) hδ)
        refine ⟨max J (k + 1), lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _),
          fun x hx ↦ ?_⟩
        have hdist : dist (g x : ℝ) (f (N₀.enum (N₁.enum (max J (k + 1)))) x : ℝ) < diff x₀ :=
          hJ (max J (k + 1)) (le_max_left _ _) x hx
        have hsub : (f (N₀.enum (N₁.enum (max J (k + 1)))) x : ℝ) - (g x : ℝ) < diff x₀ :=
          lt_of_le_of_lt (le_abs_self _) (by rw [dist_comm, Real.dist_eq] at hdist; exact hdist)
        have hle_min : diff x₀ ≤ diff x := hx₀_min hx
        change (f (N₀.enum (N₁.enum (max J (k + 1)))) x : ℝ) ≤ (f (N₀.enum (N₁.enum k)) x : ℝ)
        dsimp only [diff] at hsub hle_min
        linarith
      let uSub : ℕ → {k : ℕ // K₀ ≤ k} :=
        Nat.rec (motive := fun _ ↦ {k : ℕ // K₀ ≤ k}) ⟨K₀, le_rfl⟩ fun _ cur ↦
          ⟨(hstep cur.val cur.property).choose, le_trans cur.property
              (hstep cur.val cur.property).choose_spec.1.le⟩
      let u : ℕ → ℕ := fun t ↦ (uSub t).val
      have hu_strict : StrictMono u := strictMono_nat_of_lt_succ fun t ↦
        (hstep (uSub t).val (uSub t).property).choose_spec.1
      have hN_strict : StrictMono (fun t ↦ N₀.enum (N₁.enum (u t))) :=
        N₀.strictMono_enum.comp (N₁.strictMono_enum.comp hu_strict)
      let N : InfSubNat := InfSubNat.ofStrictMono (fun t ↦ N₀.enum (N₁.enum (u t))) hN_strict
      have hN_eq : ∀ t, N.enum t = N₀.enum (N₁.enum (u t)) := fun t ↦
        congrFun (InfSubNat.enum_ofStrictMono _ hN_strict) t
      refine ⟨N, P, g, hP_perf, hg_cont, ?_, Or.inr fun k₁ k₂ hk x hx ↦ ?_⟩
      · simpa [hN_eq] using hthin u hu_strict
      · have hanti : Antitone (fun t ↦ f (N.enum t) x) := antitone_nat_of_succ_le fun t ↦ by
          rw [hN_eq t, hN_eq (t + 1)]
          exact (hstep (uSub t).val (uSub t).property).choose_spec.2 x hx
        exact hanti hk
    · have heq_all : ∀ k ≥ K₀, ∀ x ∈ Set.univ.pi P, f (N₀.enum (N₁.enum k)) x = g x := by
        intro k hk x hx
        obtain ⟨z, hzC, rfl⟩ := hP_image x hx
        rw [hf_eq, hg_comp z]
        have hval := hh_const_C k hk z hzC
        have hhalf : h (N₁.enum K₀) (Φ₂ z₀) = halfU := by simp [h, hlt0, hgt0]
        rw [hhalf] at hval
        dsimp only [h] at hval
        split_ifs at hval with h1' h2'
        · exact absurd (congrArg Subtype.val hval) (by norm_num [halfU])
        · exact absurd (congrArg Subtype.val hval) (by norm_num [halfU])
        · exact le_antisymm (not_lt.mp h2') (not_lt.mp h1')
      let u : ℕ → ℕ := fun t ↦ K₀ + t
      have hu_strict : StrictMono u := fun _ _ hab ↦ Nat.add_lt_add_left hab K₀
      have hN_strict : StrictMono (fun t ↦ N₀.enum (N₁.enum (u t))) :=
        N₀.strictMono_enum.comp (N₁.strictMono_enum.comp hu_strict)
      let N : InfSubNat := InfSubNat.ofStrictMono (fun t ↦ N₀.enum (N₁.enum (u t))) hN_strict
      have hN_eq : ∀ t, N.enum t = N₀.enum (N₁.enum (K₀ + t)) := fun t ↦
        congrFun (InfSubNat.enum_ofStrictMono _ hN_strict) t
      refine ⟨N, P, g, hP_perf, hg_cont, ?_, Or.inl fun k₁ k₂ _ x hx ↦ ?_⟩
      · simpa [hN_eq] using hthin u hu_strict
      · rw [hN_eq k₁, hN_eq k₂, heq_all (K₀ + k₁) (Nat.le_add_right _ _) x hx,
          heq_all (K₀ + k₂) (Nat.le_add_right _ _) x hx]

/-- Universe-polymorphic Laver convergence theorem on any countable product $\prod_{m \in
\mathbb{N}} Q_m$ of nonempty perfect subsets $Q_m \subseteq X_m$ of Polish spaces $X_m$: every
sequence of functions $f_n : \prod_{m \in \mathbb{N}} X_m \to [0, 1]$ continuous on $\prod_{m \in
\mathbb{N}} Q_m$ admits an infinite index set $N$ and compact nonempty perfect subsets $P_m
\subseteq Q_m$ on whose product $(f_{N(k)})_{k \in \mathbb{N}}$ converges uniformly and
monotonically to a continuous limit. -/
theorem laver_continuous_perfectCube.{u}
    {X : ℕ → Type u} [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    {Q : ∀ m : ℕ, Set (X m)} (hQ : ∀ m : ℕ, Perfect (Q m) ∧ (Q m).Nonempty)
    (f : ℕ → (∀ m : ℕ, X m) → unitInterval)
    (hf : ∀ n : ℕ, ContinuousOn (f n) (Set.univ.pi Q)) :
    ∃ (N : InfSubNat) (P : ∀ m : ℕ, Set (X m))
      (g : (∀ m : ℕ, X m) → unitInterval),
      (∀ m : ℕ, IsCompact (P m) ∧ Perfect (P m) ∧ (P m).Nonempty ∧ P m ⊆ Q m) ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  classical
  let _ := fun m ↦ TopologicalSpace.upgradeIsCompletelyMetrizable (X m)
  choose e heQ he_cont he_inj using fun m ↦
    (hQ m).1.exists_nat_bool_injection (hQ m).2
  let Φ : (ℕ → (ℕ → Bool)) → (∀ m : ℕ, X m) := fun z m ↦ e m (z m)
  have hΦ_cont : Continuous Φ := continuous_pi fun m ↦ (he_cont m).comp (continuous_apply m)
  have hΦ_inj : Injective Φ := fun z₁ z₂ h ↦ funext fun m ↦ he_inj m (congrFun h m)
  have hΦ_mem : ∀ z : ℕ → (ℕ → Bool), Φ z ∈ Set.univ.pi Q :=
    fun z m _ ↦ heQ m (Set.mem_range_self (z m))
  let f₀ : ℕ → (ℕ → (ℕ → Bool)) → unitInterval := fun n z ↦ f n (Φ z)
  have hf₀ : ∀ n : ℕ, Continuous (f₀ n) := fun n ↦
    (hf n).comp_continuous hΦ_cont hΦ_mem
  obtain ⟨N, P₀, g₀, hP₀, -, hunif₀, hmono₀⟩ := laver_continuous f₀ hf₀
  let P : ∀ m : ℕ, Set (X m) := fun m ↦ e m '' P₀ m
  have hP_image : ∀ x ∈ Set.univ.pi P, ∃ z ∈ Set.univ.pi P₀, Φ z = x := by
    intro x hx
    choose z hzP₀ hzx using fun m ↦ hx m (Set.mem_univ m)
    exact ⟨z, fun m _ ↦ hzP₀ m, funext hzx⟩
  let g : (∀ m : ℕ, X m) → unitInterval := fun x ↦
    if hx : ∃ z : ℕ → (ℕ → Bool), Φ z = x then g₀ hx.choose else 0
  have hg_comp : ∀ z : ℕ → (ℕ → Bool), g (Φ z) = g₀ z := by
    intro z
    have hex : ∃ w : ℕ → (ℕ → Bool), Φ w = Φ z := ⟨z, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact congrArg g₀ (hΦ_inj hex.choose_spec)
  have hP_sub : Set.univ.pi P ⊆ Set.univ.pi Q := by
    intro x hx m _
    obtain ⟨w, -, hw⟩ := hx m (Set.mem_univ m)
    rw [← hw]
    exact heQ m (Set.mem_range_self w)
  have hunif : TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
      (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif₀ ⊢
    intro ε hε
    filter_upwards [hunif₀ ε hε] with k hk x hx
    obtain ⟨z, hz, rfl⟩ := hP_image x hx
    simpa [f₀, hg_comp z] using hk z hz
  have hg_cont : ContinuousOn g (Set.univ.pi P) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine hunif.continuousOn (Filter.Eventually.of_forall fun k ↦ ?_).frequently
    exact continuous_subtypeVal.comp_continuousOn ((hf (N.enum k)).mono hP_sub)
  refine ⟨N, P, g, ?_, hg_cont, hunif, ?_⟩
  · intro m
    refine ⟨((hP₀ m).1.isClosed.isCompact.image (he_cont m)),
      perfect_image_of_continuous_injective (he_cont m) (he_inj m) (hP₀ m).1,
      (hP₀ m).2.image (e m), ?_⟩
    rintro _ ⟨w, -, rfl⟩
    exact heQ m (Set.mem_range_self w)
  · rcases hmono₀ with hmono | hanti
    · refine Or.inl fun k₁ k₂ hk x hx ↦ ?_
      obtain ⟨z, hz, rfl⟩ := hP_image x hx
      exact hmono hk z hz
    · refine Or.inr fun k₁ k₂ hk x hx ↦ ?_
      obtain ⟨z, hz, rfl⟩ := hP_image x hx
      exact hanti hk z hz

/-- Whole-space Laver convergence theorem for continuous functions on any countable product
$\prod_{m \in \mathbb{N}} Q_m$ of nonempty perfect Polish spaces. -/
theorem laver_continuous_polish.{u}
    {Q : ℕ → Type u} [∀ m, TopologicalSpace (Q m)] [∀ m, PolishSpace (Q m)]
    [∀ m, PerfectSpace (Q m)] [∀ m, Nonempty (Q m)]
    (f : ℕ → (∀ m : ℕ, Q m) → unitInterval)
    (hf : ∀ n : ℕ, Continuous (f n)) :
    ∃ (N : InfSubNat) (P : ∀ m : ℕ, Set (Q m))
      (g : (∀ m : ℕ, Q m) → unitInterval),
      (∀ m : ℕ, IsCompact (P m) ∧ Perfect (P m) ∧ (P m).Nonempty) ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  obtain ⟨N, P, g, hP, hg, hunif, hmono⟩ :=
    laver_continuous_perfectCube (Q := fun _ ↦ Set.univ)
      (fun m ↦ ⟨PerfectSpace.univ_perfect (α := Q m), Set.univ_nonempty⟩) f
      (fun n ↦ (hf n).continuousOn)
  exact ⟨N, P, g, fun m ↦ ⟨(hP m).1, (hP m).2.1, (hP m).2.2.1⟩, hg, hunif, hmono⟩

/-- Laver convergence theorem for Baire-measurable functions on any countable product
$\prod_{m \in \mathbb{N}} Q_m$ of nonempty perfect Polish spaces: if every open preimage under each
$f_n : \prod_{m \in \mathbb{N}} Q_m \to [0, 1]$ has the Baire property, there exist $N \in
[\mathbb{N}]^\infty$, compact nonempty perfect subsets $P_m \subseteq Q_m$, and a limit $g$
continuous on $\prod_{m \in \mathbb{N}} P_m$ to which $(f_{N(k)})_{k \in \mathbb{N}}$ converges
uniformly and monotonically on $\prod_{m \in \mathbb{N}} P_m$. -/
theorem laver_baireMeasurable.{u}
    {Q : ℕ → Type u} [∀ m, TopologicalSpace (Q m)] [∀ m, PolishSpace (Q m)]
    [∀ m, PerfectSpace (Q m)] [∀ m, Nonempty (Q m)]
    (f : ℕ → (∀ m : ℕ, Q m) → unitInterval)
    (hf : ∀ (n : ℕ) (U : Set unitInterval), IsOpen U → BaireMeasurableSet (f n ⁻¹' U)) :
    ∃ (N : InfSubNat) (P : ∀ m : ℕ, Set (Q m))
      (g : (∀ m : ℕ, Q m) → unitInterval),
      (∀ m : ℕ, IsCompact (P m) ∧ Perfect (P m) ∧ (P m).Nonempty) ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) := by
  choose G _ hG_res hG_cont using fun n ↦
    TauCeti.exists_isGδ_mem_residual_continuousOn (hf n)
  have hInter_res : (⋂ n : ℕ, G n) ∈ residual (∀ m : ℕ, Q m) :=
    countable_iInter_mem.mpr hG_res
  obtain ⟨e, -, he_perf, he_sub⟩ := exists_cantorCube_subset_of_mem_residual hInter_res
  have hf_contOn : ∀ n : ℕ, ContinuousOn (f n) (Set.univ.pi fun m ↦ Set.range (e m)) :=
    fun n ↦ (hG_cont n).mono (he_sub.trans (Set.iInter_subset G n))
  obtain ⟨N, P, g, hP, hg, hunif, hmono⟩ :=
    laver_continuous_perfectCube (fun m ↦ ⟨(he_perf m).2.1, (he_perf m).2.2⟩) f hf_contOn
  exact ⟨N, P, g, fun m ↦ ⟨(hP m).1, (hP m).2.1, (hP m).2.2.1⟩, hg, hunif, hmono⟩

/-- Laver convergence theorem for Borel measurable functions on any countable product
$\prod_{m \in \mathbb{N}} Q_m$ of nonempty perfect Polish Borel spaces. -/
theorem laver_borelMeasurable.{u}
    {Q : ℕ → Type u} [∀ m, TopologicalSpace (Q m)] [∀ m, PolishSpace (Q m)]
    [∀ m, PerfectSpace (Q m)] [∀ m, Nonempty (Q m)]
    [∀ m, MeasurableSpace (Q m)] [∀ m, BorelSpace (Q m)]
    (f : ℕ → (∀ m : ℕ, Q m) → unitInterval)
    (hf : ∀ n : ℕ, Measurable (f n)) :
    ∃ (N : InfSubNat) (P : ∀ m : ℕ, Set (Q m))
      (g : (∀ m : ℕ, Q m) → unitInterval),
      (∀ m : ℕ, IsCompact (P m) ∧ Perfect (P m) ∧ (P m).Nonempty) ∧
      ContinuousOn g (Set.univ.pi P) ∧
      TendstoUniformlyOn (fun k x ↦ (f (N.enum k) x : ℝ))
        (fun x ↦ (g x : ℝ)) atTop (Set.univ.pi P) ∧
      ((∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₁) x ≤ f (N.enum k₂) x) ∨
       (∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ∀ x ∈ Set.univ.pi P,
          f (N.enum k₂) x ≤ f (N.enum k₁) x)) :=
  laver_baireMeasurable f fun n _ hU ↦ ((hf n) hU.measurableSet).baireMeasurableSet

end LaverTheoremAndCorollaries

end Descriptive
