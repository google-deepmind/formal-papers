module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Order.Lattice

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.UrysohnsLemma

/-!
# Lawson's Joint Continuity Theorem for Compact Semitopological Semilattices

This module proves **Lawson's theorem** (Lawson, *Illinois J. Math.* 18, 1974; *Pacific J. Math.*
66, 1976; Gierz, Hofmann, Keimel, Lawson, Mislove, and Scott, *Continuous Lattices and Domains*,
Theorem VII-4.8): every compact Hausdorff semitopological semilattice is a topological semilattice
(its binary operation is jointly continuous).

## Main declarations

- `ContinuousAt.mul_of_commMonoid_compact_metric_one_left`: in any compact metric commutative
  monoid with separately continuous multiplication, multiplication is jointly continuous at
  `(1, y)` for every `y`.
- `ContinuousMul.of_compactSpace_metricSpace_separatelyContinuousMul_idempotent`: every compact
  metric commutative idempotent semigroup with separately continuous multiplication has jointly
  continuous multiplication.
- `ContinuousMul.of_compactSpace_t2_separatelyContinuousMul_idempotent`: **Lawson's theorem** in
  multiplicative form, proving that every compact Hausdorff commutative idempotent semigroup with
  separately continuous multiplication is a topological semigroup.
- `ContinuousSup.of_compactSpace_t2_separatelyContinuousSup`,
  `ContinuousInf.of_compactSpace_t2_separatelyContinuousInf`: join-semilattice and
  meet-semilattice formulations on compact Hausdorff spaces.

## References

* Damian Siejwa, *Closure operators on semilattice-ordered semigroups and spectrality of induced
  operations*, arXiv:2607.25674 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

/-! ### Joint continuity at the identity on compact metric commutative monoids -/

private lemma eq_of_tendsto_mul_one_left {M : Type*} [CommMonoid M] [MetricSpace M]
    [CompactSpace M] [SeparatelyContinuousMul M] {u v : ℕ → M} {y d : M}
    (hu : Tendsto u atTop (𝓝 1)) (hv : Tendsto v atTop (𝓝 y))
    (huv : Tendsto (fun n ↦ u n * v n) atTop (𝓝 d)) : d = y := by
  have hex : ∀ k : ℕ, ∃ p : M,
      dist p 1 < 1 / (k + 1 : ℝ) ∧ dist (d * p) (y * p) ≤ 1 / (k + 1 : ℝ) := by
    intro k
    let ε : ℝ := 1 / (k + 1 : ℝ)
    have hε : 0 < ε := by positivity
    let O : Set M := Metric.ball (1 : M) ε
    have hOo : IsOpen O := Metric.isOpen_ball
    have _ : BaireSpace O := hOo.baireSpace
    have _ : Nonempty O := ⟨⟨1, Metric.mem_ball_self hε⟩⟩
    let F : ℕ → Set O := fun N ↦ {w : O | ∀ n ≥ N, dist (v n * w.val) (y * w.val) ≤ ε}
    have hFcl : ∀ N, IsClosed (F N) := by
      intro N
      have heq : F N = ⋂ (n : ℕ) (_ : n ≥ N), {w : O | dist (v n * w.val) (y * w.val) ≤ ε} := by
        ext w
        simp [F]
      rw [heq]
      refine isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ ?_
      have hc : Continuous (fun w : O ↦ dist (v n * w.val) (y * w.val)) :=
        ((continuous_const_mul (v n)).comp continuous_subtypeVal).dist
          ((continuous_const_mul y).comp continuous_subtypeVal)
      exact isClosed_le hc continuous_const
    have hFcov : (⋃ N : ℕ, F N) = Set.univ := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, F, Set.mem_ofPred_eq]
      have hvw : Tendsto (fun n ↦ v n * w.val) atTop (𝓝 (y * w.val)) :=
        (continuous_mul_const w.val).continuousAt.tendsto.comp hv
      have hev : ∀ᶠ n in atTop, dist (v n * w.val) (y * w.val) < ε :=
        Metric.tendsto_nhds.1 hvw ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
      exact ⟨N, fun n hn ↦ (hN n hn).le⟩
    have hint : ∃ N : ℕ, (interior (F N)).Nonempty := by
      by_contra hno
      push Not at hno
      have hd : ∀ N : ℕ, Dense ((F N)ᶜ) := by
        intro N
        rw [dense_iff_closure_eq, closure_compl, hno N, compl_empty]
      have hne := (dense_iInter_of_isOpen_nat (fun N ↦ (hFcl N).isOpen_compl) hd).nonempty
      obtain ⟨w, hw⟩ := hne
      have hmem : w ∈ ⋃ N : ℕ, F N := hFcov ▸ Set.mem_univ w
      obtain ⟨N, hwN⟩ := Set.mem_iUnion.1 hmem
      exact Set.mem_iInter.1 hw N hwN
    obtain ⟨N₀, w₀, hw₀⟩ := hint
    let U : Set M := Subtype.val '' interior (F N₀)
    have hUo : IsOpen U := hOo.isOpenMap_subtypeVal _ isOpen_interior
    have hpU : w₀.val ∈ U := ⟨w₀, hw₀, rfl⟩
    have hup : Tendsto (fun n ↦ u n * w₀.val) atTop (𝓝 w₀.val) := by
      simpa [Function.comp_def, one_mul] using
        (continuous_mul_const w₀.val).continuousAt.tendsto.comp hu
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hup.eventually (hUo.mem_nhds hpU))
    have hlim : Tendsto (fun n ↦ dist ((u n * v n) * w₀.val) (y * (u n * w₀.val)))
        atTop (𝓝 (dist (d * w₀.val) (y * w₀.val))) := by
      have h1 : Tendsto (fun n ↦ (u n * v n) * w₀.val) atTop (𝓝 (d * w₀.val)) :=
        (continuous_mul_const w₀.val).continuousAt.tendsto.comp huv
      have h2 : Tendsto (fun n ↦ y * (u n * w₀.val)) atTop (𝓝 (y * w₀.val)) :=
        (continuous_const_mul y).continuousAt.tendsto.comp hup
      exact h1.dist h2
    have hle : dist (d * w₀.val) (y * w₀.val) ≤ ε := by
      refine le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨max N₀ N₁, fun n hn ↦ ?_⟩)
      obtain ⟨z, hz, hzeq⟩ := hN₁ n (le_of_max_le_right hn)
      have hzF : z ∈ F N₀ := interior_subset hz
      have hb := hzF n (le_of_max_le_left hn)
      rw [hzeq] at hb
      have heq_mul : v n * (u n * w₀.val) = (u n * v n) * w₀.val := by
        rw [← mul_assoc, mul_comm (v n) (u n)]
      rwa [heq_mul] at hb
    exact ⟨w₀.val, Metric.mem_ball.1 w₀.property, hle⟩
  choose p hp_dist hp_mul using hex
  have hp_one : Tendsto p atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hp_dist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hdp : Tendsto (fun k ↦ d * p k) atTop (𝓝 d) := by
    simpa [Function.comp_def, mul_one] using
      (continuous_const_mul d).continuousAt.tendsto.comp hp_one
  have hyp : Tendsto (fun k ↦ y * p k) atTop (𝓝 y) := by
    simpa [Function.comp_def, mul_one] using
      (continuous_const_mul y).continuousAt.tendsto.comp hp_one
  have hzero : Tendsto (fun k ↦ dist (d * p k) (y * p k)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) hp_mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hdist : dist d y = 0 := tendsto_nhds_unique (hdp.dist hyp) hzero
  exact dist_eq_zero.1 hdist

/-- In any compact metric commutative monoid with separately continuous multiplication,
multiplication is jointly continuous at `(1, y)` for every `y`. -/
theorem ContinuousAt.mul_of_commMonoid_compact_metric_one_left {M : Type*} [CommMonoid M]
    [MetricSpace M] [CompactSpace M] [SeparatelyContinuousMul M] (y : M) :
    ContinuousAt (fun q : M × M ↦ q.1 * q.2) (1, y) := by
  by_contra hnot
  rw [Metric.continuousAt_iff] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hbad⟩ := hnot
  have hex : ∀ k : ℕ, ∃ q : M × M,
      dist q (1, y) < 1 / (k + 1 : ℝ) ∧ δ ≤ dist (q.1 * q.2) y := by
    intro k
    obtain ⟨q, hq1, hq2⟩ := hbad (1 / (k + 1 : ℝ)) (by positivity)
    exact ⟨q, hq1, by simpa [one_mul] using hq2⟩
  choose s hs_lt hs_ge using hex
  have hs : Tendsto s atTop (𝓝 (1, y)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hs_lt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨d, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k ↦ (s k).1 * (s k).2) (fun _ ↦ Set.mem_univ _)
  have hs1 : Tendsto (fun k ↦ (s (ψ k)).1) atTop (𝓝 1) :=
    (continuous_fst.continuousAt.tendsto.comp hs).comp hψ_mono.tendsto_atTop
  have hs2 : Tendsto (fun k ↦ (s (ψ k)).2) atTop (𝓝 y) :=
    (continuous_snd.continuousAt.tendsto.comp hs).comp hψ_mono.tendsto_atTop
  have hdy : d = y := eq_of_tendsto_mul_one_left hs1 hs2 hψ_lim
  subst hdy
  have hzero : Tendsto (fun k ↦ dist ((s (ψ k)).1 * (s (ψ k)).2) d) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hψ_lim
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hzero.eventually (Iio_mem_nhds hδ))
  linarith [hs_ge (ψ K), Set.mem_Iio.1 (hK K le_rfl)]

/-! ### Compact metric semitopological semilattices -/

private abbrev principalIdeal {M : Type*} [CommSemigroup M] (c : M) : Type _ :=
  {u : M // u * c = u}

@[instance_reducible]
private def commMonoidPrincipalIdeal {M : Type*} [CommSemigroup M]
    (hidem : ∀ x : M, x * x = x) (c : M) : CommMonoid (principalIdeal c) where
  mul u v := ⟨u.val * v.val, by rw [mul_assoc, v.property]⟩
  mul_assoc a b d := Subtype.ext (mul_assoc a.val b.val d.val)
  one := ⟨c, hidem c⟩
  one_mul a := Subtype.ext ((mul_comm c a.val).trans a.property)
  mul_one a := Subtype.ext a.property
  mul_comm a b := Subtype.ext (mul_comm a.val b.val)

private lemma tendsto_subtype_mk_of_val {X α : Type*} [TopologicalSpace α] {p : α → Prop}
    {l : Filter X} {f : X → {a : α // p a}} {x : {a : α // p a}}
    (hf : Tendsto (fun i ↦ (f i).val) l (𝓝 x.val)) : Tendsto f l (𝓝 x) := by
  rwa [nhds_induced, tendsto_comap_iff]

private lemma tendsto_mul_principalIdeal {M : Type*} [CommSemigroup M] [MetricSpace M]
    [CompactSpace M] [SeparatelyContinuousMul M] (hidem : ∀ x : M, x * x = x) (c : M)
    {u v : ℕ → principalIdeal c} {y : principalIdeal c}
    (hu : Tendsto u atTop (𝓝 ⟨c, hidem c⟩)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n ↦ (u n).val * (v n).val) atTop (𝓝 y.val) := by
  let _ : CommMonoid (principalIdeal c) := commMonoidPrincipalIdeal hidem c
  have hcl : IsClosed {z : M | z * c = z} := isClosed_eq (continuous_mul_const c) continuous_id
  have _ : CompactSpace (principalIdeal c) := isCompact_iff_compactSpace.1 hcl.isCompact
  have _ : SeparatelyContinuousMul (principalIdeal c) :=
    ⟨fun {a} ↦ ((continuous_const_mul a.val).comp continuous_subtypeVal).subtype_mk _,
     fun {a} ↦ ((continuous_mul_const a.val).comp continuous_subtypeVal).subtype_mk _⟩
  have hcont : ContinuousAt (fun q : principalIdeal c × principalIdeal c ↦ q.1 * q.2) (1, y) :=
    ContinuousAt.mul_of_commMonoid_compact_metric_one_left y
  have hprod : Tendsto (fun n ↦ (u n, v n)) atTop (𝓝 (1, y)) := hu.prodMk_nhds hv
  have hlim : Tendsto (fun n ↦ u n * v n) atTop (𝓝 (1 * y)) := hcont.tendsto.comp hprod
  rw [one_mul] at hlim
  exact continuous_subtypeVal.continuousAt.tendsto.comp hlim

private lemma closed_order_of_compact_metric_idempotent {M : Type*} [CommSemigroup M]
    [MetricSpace M] [CompactSpace M] [SeparatelyContinuousMul M]
    (hidem : ∀ x : M, x * x = x) {w x : ℕ → M} {z a : M}
    (hw : Tendsto w atTop (𝓝 z)) (hx : Tendsto x atTop (𝓝 a))
    (hle : ∀ n, w n * x n = w n) : z * a = z := by
  let u : ℕ → principalIdeal z := fun n ↦
    ⟨w n * z, by rw [mul_assoc, hidem z]⟩
  let v : ℕ → principalIdeal z := fun n ↦
    ⟨x n * z, by rw [mul_assoc, hidem z]⟩
  let y : principalIdeal z := ⟨a * z, by rw [mul_assoc, hidem z]⟩
  have hu : Tendsto u atTop (𝓝 ⟨z, hidem z⟩) := by
    refine tendsto_subtype_mk_of_val ?_
    simpa [Function.comp_def, hidem z] using (continuous_mul_const z).continuousAt.tendsto.comp hw
  have hv : Tendsto v atTop (𝓝 y) :=
    tendsto_subtype_mk_of_val ((continuous_mul_const z).continuousAt.tendsto.comp hx)
  have hlim1 : Tendsto (fun n ↦ (u n).val * (v n).val) atTop (𝓝 y.val) :=
    tendsto_mul_principalIdeal hidem z hu hv
  have heq : ∀ n, (u n).val * (v n).val = w n * z := by
    intro n
    change (w n * z) * (x n * z) = w n * z
    calc
      (w n * z) * (x n * z) = (w n * x n) * (z * z) := by
        rw [mul_assoc, ← mul_assoc z (x n) z, mul_comm z (x n), mul_assoc (x n) z z, ← mul_assoc]
      _ = w n * z := by rw [hle n, hidem z]
  have hlim2 : Tendsto (fun n ↦ (u n).val * (v n).val) atTop (𝓝 z) := by
    simp_rw [heq]
    simpa [Function.comp_def, hidem z] using (continuous_mul_const z).continuousAt.tendsto.comp hw
  have hyz : a * z = z := tendsto_nhds_unique hlim1 hlim2
  exact (mul_comm z a).trans hyz

/-- Every compact metric commutative idempotent semigroup with separately continuous multiplication
has jointly continuous multiplication. -/
theorem ContinuousMul.of_compactSpace_metricSpace_separatelyContinuousMul_idempotent (M : Type*)
    [CommSemigroup M] [MetricSpace M] [CompactSpace M] [SeparatelyContinuousMul M]
    (hidem : ∀ x : M, x * x = x) : ContinuousMul M := by
  refine ⟨SeqContinuous.continuous fun s p hs ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0)) fun _ prev ↦
    Classical.choose (hfreq (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hfreq (φ k + 1))).1
  have hφ_dist : ∀ k : ℕ, δ ≤ dist ((s (φ k)).1 * (s (φ k)).2) (p.1 * p.2) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hfreq 0)).2
    | succ m => exact (Classical.choose_spec (hfreq (φ m + 1))).2
  obtain ⟨d, _, ψ, hψ_mono, hd_lim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k ↦ (s (φ k)).1 * (s (φ k)).2) (fun _ ↦ Set.mem_univ _)
  let a : ℕ → M := fun k ↦ (s (φ (ψ k))).1
  let b : ℕ → M := fun k ↦ (s (φ (ψ k))).2
  have ha : Tendsto a atTop (𝓝 p.1) :=
    (continuous_fst.continuousAt.tendsto.comp hs).comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hb : Tendsto b atTop (𝓝 p.2) :=
    (continuous_snd.continuousAt.tendsto.comp hs).comp (hφ_mono.comp hψ_mono).tendsto_atTop
  let c : M := p.1 * p.2
  let u : ℕ → principalIdeal c := fun k ↦ ⟨a k * c, by rw [mul_assoc, hidem c]⟩
  let v : ℕ → principalIdeal c := fun k ↦ ⟨b k * c, by rw [mul_assoc, hidem c]⟩
  have hc1 : p.1 * c = c := by simp [c, ← mul_assoc, hidem p.1]
  have hc2 : p.2 * c = c := by
    calc
      p.2 * (p.1 * p.2) = p.1 * (p.2 * p.2) := by rw [← mul_assoc, mul_comm p.2 p.1, mul_assoc]
      _ = c := by rw [hidem p.2]
  have hu : Tendsto u atTop (𝓝 ⟨c, hidem c⟩) := by
    refine tendsto_subtype_mk_of_val ?_
    simpa [Function.comp_def, hc1] using (continuous_mul_const c).continuousAt.tendsto.comp ha
  have hv : Tendsto v atTop (𝓝 ⟨c, hidem c⟩) := by
    refine tendsto_subtype_mk_of_val ?_
    simpa [Function.comp_def, hc2] using (continuous_mul_const c).continuousAt.tendsto.comp hb
  have hlim_c1 : Tendsto (fun k ↦ (u k).val * (v k).val) atTop (𝓝 c) :=
    tendsto_mul_principalIdeal hidem c hu hv
  have heq_uv : ∀ k, (u k).val * (v k).val = (a k * b k) * c := by
    intro k
    change (a k * c) * (b k * c) = (a k * b k) * c
    calc
      (a k * c) * (b k * c) = (a k * b k) * (c * c) := by
        rw [mul_assoc, ← mul_assoc c (b k) c, mul_comm c (b k), mul_assoc (b k) c c, ← mul_assoc]
      _ = (a k * b k) * c := by rw [hidem c]
  have hlim_c2 : Tendsto (fun k ↦ (u k).val * (v k).val) atTop (𝓝 (d * c)) := by
    simp_rw [heq_uv]
    exact (continuous_mul_const c).continuousAt.tendsto.comp hd_lim
  have hdc_eq_c : d * c = c := tendsto_nhds_unique hlim_c2 hlim_c1
  have hda : d * p.1 = d :=
    closed_order_of_compact_metric_idempotent hidem hd_lim ha fun k ↦ by
      change (a k * b k) * a k = a k * b k
      rw [mul_comm (a k) (b k), mul_assoc, hidem (a k)]
  have hdb : d * p.2 = d :=
    closed_order_of_compact_metric_idempotent hidem hd_lim hb fun k ↦ by
      change (a k * b k) * b k = a k * b k
      rw [mul_assoc, hidem (b k)]
  have hdc_eq_d : d * c = d := by rw [show c = p.1 * p.2 from rfl, ← mul_assoc, hda, hdb]
  have hd_eq : d = p.1 * p.2 := hdc_eq_d.symm.trans hdc_eq_c
  have hzero : Tendsto (fun k ↦ dist (a k * b k) d) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hd_lim
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hzero.eventually (Iio_mem_nhds hδ))
  have hbad := hφ_dist (ψ K)
  rw [← hd_eq] at hbad
  linarith [Set.mem_Iio.1 (hK K le_rfl)]

/-! ### General compact Hausdorff semitopological semilattices -/

/-- **Lawson's theorem** (Gierz et al., *Continuous Lattices and Domains*, Theorem VII-4.8):
every compact Hausdorff commutative idempotent semigroup with separately continuous multiplication
has jointly continuous multiplication. -/
theorem ContinuousMul.of_compactSpace_t2_separatelyContinuousMul_idempotent (S : Type*)
    [CommSemigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [SeparatelyContinuousMul S] (hidem : ∀ x : S, x * x = x) : ContinuousMul S := by
  classical
  refine ⟨?_⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, b₀⟩
  by_contra hnot
  rw [continuousAt_def] at hnot
  push Not at hnot
  obtain ⟨W₀, hW₀_nhds, hW₀_bad⟩ := hnot
  obtain ⟨V₀, hV₀W₀, hV₀o, habV₀⟩ := mem_nhds_iff.1 hW₀_nhds
  obtain ⟨φ, hφ_ab, hφ_compl, _⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton hV₀o.isClosed_compl
      (Set.disjoint_singleton_left.2 (Set.notMem_compl_iff.2 habV₀))
  have hφ_cont : Continuous φ := φ.continuous
  have hrect : ∀ U V : Set S, IsOpen U → a₀ ∈ U → IsOpen V → b₀ ∈ V →
      ∃ x ∈ U, ∃ y ∈ V, φ (x * y) = 1 := by
    intro U V hUo haU hVo hbV
    have hnot_sub : ¬ (U ×ˢ V ⊆ (fun q : S × S ↦ q.1 * q.2) ⁻¹' V₀) := by
      intro hsub
      exact hW₀_bad (Filter.mem_of_superset ((hUo.prod hVo).mem_nhds ⟨haU, hbV⟩)
        (hsub.trans (Set.preimage_mono hV₀W₀)))
    obtain ⟨⟨x, y⟩, ⟨hxU, hyV⟩, hxyV₀⟩ := Set.not_subset.1 hnot_sub
    exact ⟨x, hxU, y, hyV, hφ_compl hxyV₀⟩
  let stepPair : (n : ℕ) → (F : Finset S) → Σ' (xy : S × S),
      (|φ xy.1 - φ a₀| < 1 / (n + 1 : ℝ) ∧
        ∀ u ∈ F, |φ (xy.1 * u) - φ (a₀ * u)| < 1 / (n + 1 : ℝ)) ∧
      (|φ xy.2 - φ b₀| < 1 / (n + 1 : ℝ) ∧
        ∀ u ∈ F, |φ (xy.2 * u) - φ (b₀ * u)| < 1 / (n + 1 : ℝ)) ∧
      φ (xy.1 * xy.2) = 1 := fun n F ↦ by
    let r : ℝ := 1 / (n + 1 : ℝ)
    have hr : 0 < r := by positivity
    let U : Set S := {x : S | |φ x - φ a₀| < r} ∩
      ⋂ (u : F), {x : S | |φ (x * u.val) - φ (a₀ * u.val)| < r}
    let V : Set S := {y : S | |φ y - φ b₀| < r} ∩
      ⋂ (u : F), {y : S | |φ (y * u.val) - φ (b₀ * u.val)| < r}
    have hUo : IsOpen U :=
      (isOpen_lt ((hφ_cont.sub continuous_const).abs) continuous_const).inter
        (isOpen_iInter_of_finite fun u ↦ isOpen_lt
          (((hφ_cont.comp (continuous_mul_const u.val)).sub continuous_const).abs) continuous_const)
    have hVo : IsOpen V :=
      (isOpen_lt ((hφ_cont.sub continuous_const).abs) continuous_const).inter
        (isOpen_iInter_of_finite fun u ↦ isOpen_lt
          (((hφ_cont.comp (continuous_mul_const u.val)).sub continuous_const).abs) continuous_const)
    have haU : a₀ ∈ U := by
      refine ⟨by simp [hr], Set.mem_iInter.2 fun u ↦ by simp [hr]⟩
    have hbV : b₀ ∈ V := by
      refine ⟨by simp [hr], Set.mem_iInter.2 fun u ↦ by simp [hr]⟩
    have hex := hrect U V hUo haU hVo hbV
    let x := Classical.choose hex
    have hx := Classical.choose_spec hex
    let y := Classical.choose hx.2
    have hy := Classical.choose_spec hx.2
    refine ⟨(x, y), ⟨hx.1.1, fun u hu ↦ Set.mem_iInter.1 hx.1.2 ⟨u, hu⟩⟩,
      ⟨hy.1.1, fun u hu ↦ Set.mem_iInter.1 hy.1.2 ⟨u, hu⟩⟩, hy.2⟩
  let Fseq : ℕ → Finset S := Nat.rec {a₀, b₀} fun n F ↦
    let xy := (stepPair n F).1
    F ∪ {xy.1, xy.2} ∪ (F ×ˢ F).image (fun q ↦ q.1 * q.2)
  let xseq : ℕ → S := fun n ↦ (stepPair n (Fseq n)).1.1
  let yseq : ℕ → S := fun n ↦ (stepPair n (Fseq n)).1.2
  have hF_succ : ∀ n, Fseq n ⊆ Fseq (n + 1) := fun n z hz ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ hz)
  have hF_mono : Monotone Fseq := monotone_nat_of_le_succ hF_succ
  let C : Set S := {z : S | ∃ n, z ∈ Fseq n}
  have ha₀C : a₀ ∈ C := ⟨0, by simp [Fseq]⟩
  have hb₀C : b₀ ∈ C := ⟨0, by simp [Fseq]⟩
  have hxC : ∀ n, xseq n ∈ C := fun n ↦
    ⟨n + 1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))⟩
  have hyC : ∀ n, yseq n ∈ C := fun n ↦
    ⟨n + 1, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  have hC_mul : ∀ u ∈ C, ∀ v ∈ C, u * v ∈ C := by
    rintro u ⟨n₁, hu⟩ v ⟨n₂, hv⟩
    refine ⟨max n₁ n₂ + 1, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(u, v), ?_, rfl⟩)⟩
    exact Finset.mem_product.2 ⟨hF_mono (le_max_left _ _) hu, hF_mono (le_max_right _ _) hv⟩
  have hC_cnt : C.Countable := by
    have heq : C = ⋃ n : ℕ, {z : S | z ∈ Fseq n} := by ext z; simp [C]
    rw [heq]
    exact Set.countable_iUnion fun n ↦ (Fseq n).finite_toSet.countable
  obtain ⟨e, he_range⟩ := hC_cnt.exists_eq_range ⟨a₀, ha₀C⟩
  have he_mem : ∀ k : ℕ, e k ∈ C := fun k ↦ he_range ▸ Set.mem_range_self k
  let H : Set S := closure C
  have hH_closed : IsClosed H := isClosed_closure
  have _ : CompactSpace H := isCompact_iff_compactSpace.1 hH_closed.isCompact
  have hH_mul : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ ∈ H := by
    have hcH : ∀ c ∈ C, ∀ h ∈ H, c * h ∈ H := by
      intro c hc h hh
      have himg : (c * ·) h ∈ (c * ·) '' closure C := ⟨h, hh, rfl⟩
      have hcl := image_closure_subset_closure_image (continuous_const_mul c) himg
      exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hC_mul c hc z hz) hcl
    intro h₁ hh₁ h₂ hh₂
    have himg : (· * h₂) h₁ ∈ (· * h₂) '' closure C := ⟨h₁, hh₁, rfl⟩
    have hcl := image_closure_subset_closure_image (continuous_mul_const h₂) himg
    exact isClosed_closure.closure_subset_iff.2
      (by rintro _ ⟨c, hc, rfl⟩; exact hcH c hc h₂ hh₂) hcl
  let π : S → (ℕ → ℝ) := fun z j ↦ Nat.casesOn j (φ z) (fun k ↦ φ (z * e k))
  have hπ_cont : Continuous π := continuous_pi fun j ↦ by
    cases j with
    | zero => exact hφ_cont
    | succ k => exact hφ_cont.comp (continuous_mul_const (e k))
  let M : Set (ℕ → ℝ) := π '' H
  have hM_comp : IsCompact M := hH_closed.isCompact.image hπ_cont
  have _ : CompactSpace M := isCompact_iff_compactSpace.1 hM_comp
  have _ : TopologicalSpace.MetrizableSpace M := UniformSpace.metrizableSpace
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let πH : H → M := fun h ↦ ⟨π h.val, h.val, h.property, rfl⟩
  have hπH_cont : Continuous πH := (hπ_cont.comp continuous_subtypeVal).subtype_mk _
  have hπH_surj : Function.Surjective πH := by rintro ⟨_, h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩
  have hπH_quot : IsQuotientMap πH := hπH_cont.isClosedMap.isQuotientMap hπH_cont hπH_surj
  -- Congruence of `π` on `H` with respect to `*`.
  have hcong_left : ∀ h₁ ∈ H, ∀ h₁' ∈ H, π h₁ = π h₁' → ∀ h₂ ∈ H, π (h₁ * h₂) = π (h₁' * h₂) := by
    intro h₁ hh₁ h₁' hh₁' heq
    have honC : ∀ c ∈ C, π (h₁ * c) = π (h₁' * c) := by
      intro c hc
      obtain ⟨m, rfl⟩ := he_range ▸ hc
      funext j
      cases j with
      | zero => exact congr_fun heq (m + 1)
      | succ k =>
        obtain ⟨r, hr⟩ := he_range ▸ hC_mul (e m) (he_mem m) (e k) (he_mem k)
        change φ ((h₁ * e m) * e k) = φ ((h₁' * e m) * e k)
        rw [mul_assoc, mul_assoc, ← hr]
        exact congr_fun heq (r + 1)
    let C_H : Set H := {h : H | h.val ∈ C}
    have hdC : Dense C_H := by
      rw [Subtype.dense_iff]
      intro z hz
      have hzH : z ∈ closure C := hz
      have hsub : C = Subtype.val '' C_H := by
        ext w
        exact ⟨fun hw ↦ ⟨⟨w, subset_closure hw⟩, hw, rfl⟩, by rintro ⟨_, hw, rfl⟩; exact hw⟩
      rwa [← hsub]
    have hclosed_eq : IsClosed {z : H | π (h₁ * z.val) = π (h₁' * z.val)} :=
      isClosed_eq (hπ_cont.comp ((continuous_const_mul h₁).comp continuous_subtypeVal))
        (hπ_cont.comp ((continuous_const_mul h₁').comp continuous_subtypeVal))
    have hsub_eq : C_H ⊆ {z : H | π (h₁ * z.val) = π (h₁' * z.val)} :=
      fun z hz ↦ honC z.val hz
    intro h₂ hh₂
    exact closure_minimal hsub_eq hclosed_eq (hdC ⟨h₂, hh₂⟩)
  have hcong : ∀ h₁ ∈ H, ∀ h₁' ∈ H, ∀ h₂ ∈ H, ∀ h₂' ∈ H,
      π h₁ = π h₁' → π h₂ = π h₂' → π (h₁ * h₂) = π (h₁' * h₂') := by
    intro h₁ hh₁ h₁' hh₁' h₂ hh₂ h₂' hh₂' heq1 heq2
    calc
      π (h₁ * h₂) = π (h₁' * h₂) := hcong_left h₁ hh₁ h₁' hh₁' heq1 h₂ hh₂
      _ = π (h₂ * h₁') := by rw [mul_comm]
      _ = π (h₂' * h₁') := hcong_left h₂ hh₂ h₂' hh₂' heq2 h₁' hh₁'
      _ = π (h₁' * h₂') := by rw [mul_comm]
  let mulM : M → M → M := fun u v ↦
    let h₁ := Function.surjInv hπH_surj u
    let h₂ := Function.surjInv hπH_surj v
    πH ⟨h₁.val * h₂.val, hH_mul h₁.val h₁.property h₂.val h₂.property⟩
  have hπH_mul : ∀ h₁ h₂ : H, mulM (πH h₁) (πH h₂) =
      πH ⟨h₁.val * h₂.val, hH_mul h₁.val h₁.property h₂.val h₂.property⟩ := by
    intro h₁ h₂
    apply Subtype.ext
    have hs1 : πH (Function.surjInv hπH_surj (πH h₁)) = πH h₁ :=
      Function.surjInv_eq hπH_surj (πH h₁)
    have hs2 : πH (Function.surjInv hπH_surj (πH h₂)) = πH h₂ :=
      Function.surjInv_eq hπH_surj (πH h₂)
    exact hcong _ (Function.surjInv hπH_surj (πH h₁)).property h₁.val h₁.property
      _ (Function.surjInv hπH_surj (πH h₂)).property h₂.val h₂.property
      (congr_arg Subtype.val hs1) (congr_arg Subtype.val hs2)
  let _ : CommSemigroup M :=
    { mul := mulM
      mul_assoc := by
        intro u v w
        obtain ⟨a, rfl⟩ := hπH_surj u
        obtain ⟨b, rfl⟩ := hπH_surj v
        obtain ⟨d, rfl⟩ := hπH_surj w
        have h1 := hπH_mul a b
        have h2 := hπH_mul ⟨a.val * b.val, hH_mul a.val a.property b.val b.property⟩ d
        have h3 := hπH_mul b d
        have h4 := hπH_mul a ⟨b.val * d.val, hH_mul b.val b.property d.val d.property⟩
        calc
          mulM (mulM (πH a) (πH b)) (πH d)
            = mulM (πH ⟨a.val * b.val, hH_mul a.val a.property b.val b.property⟩) (πH d) := by
              rw [h1]
          _ = πH ⟨(a.val * b.val) * d.val, _⟩ := h2
          _ = πH ⟨a.val * (b.val * d.val), _⟩ :=
            congr_arg πH (Subtype.ext (mul_assoc a.val b.val d.val))
          _ = mulM (πH a) (πH ⟨b.val * d.val, hH_mul b.val b.property d.val d.property⟩) := h4.symm
          _ = mulM (πH a) (mulM (πH b) (πH d)) := by rw [h3]
      mul_comm := by
        intro u v
        obtain ⟨a, rfl⟩ := hπH_surj u
        obtain ⟨b, rfl⟩ := hπH_surj v
        calc
          mulM (πH a) (πH b) = πH ⟨a.val * b.val, _⟩ := hπH_mul a b
          _ = πH ⟨b.val * a.val, _⟩ := congr_arg πH (Subtype.ext (mul_comm a.val b.val))
          _ = mulM (πH b) (πH a) := (hπH_mul b a).symm }
  have hidemM : ∀ u : M, u * u = u := by
    intro u
    obtain ⟨a, rfl⟩ := hπH_surj u
    change mulM (πH a) (πH a) = πH a
    rw [hπH_mul]
    exact congr_arg πH (Subtype.ext (hidem a.val))
  have _ : SeparatelyContinuousMul M := by
    refine ⟨fun {u} ↦ ?_, fun {v} ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hπH_surj u
      rw [hπH_quot.continuous_iff]
      have heq : ((πH a * ·) ∘ πH) =
        fun b : H ↦ πH ⟨a.val * b.val, hH_mul a.val a.property b.val b.property⟩ :=
        funext fun b ↦ hπH_mul a b
      rw [heq]
      exact hπH_cont.comp (((continuous_const_mul a.val).comp continuous_subtypeVal).subtype_mk _)
    · obtain ⟨b, rfl⟩ := hπH_surj v
      rw [hπH_quot.continuous_iff]
      have heq : ((· * πH b) ∘ πH) =
        fun a : H ↦ πH ⟨a.val * b.val, hH_mul a.val a.property b.val b.property⟩ :=
        funext fun a ↦ hπH_mul a b
      rw [heq]
      exact hπH_cont.comp (((continuous_mul_const b.val).comp continuous_subtypeVal).subtype_mk _)
  have _ : ContinuousMul M :=
    ContinuousMul.of_compactSpace_metricSpace_separatelyContinuousMul_idempotent M hidemM
  -- Now `πH (xseq n) → πH a₀` and `πH (yseq n) → πH b₀` in `M`, contradicting `φ (x_n * y_n) = 1`.
  have hx_lim : Tendsto (fun n ↦ π (xseq n)) atTop (𝓝 (π a₀)) := by
    rw [tendsto_pi_nhds]
    intro j
    cases j with
    | zero =>
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have hspec := (stepPair n (Fseq n)).2.1.1
      have hle : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact (lt_of_lt_of_le hspec hle).trans hN
    | succ k =>
      obtain ⟨n₀, hn₀⟩ := he_mem k
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine Filter.eventually_atTop.2 ⟨max n₀ N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have hmem : e k ∈ Fseq n := hF_mono (le_of_max_le_left hn) hn₀
      have hspec := (stepPair n (Fseq n)).2.1.2 (e k) hmem
      have hle : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_of_max_le_right hn) 1)
      exact (lt_of_lt_of_le hspec hle).trans hN
  have hy_lim : Tendsto (fun n ↦ π (yseq n)) atTop (𝓝 (π b₀)) := by
    rw [tendsto_pi_nhds]
    intro j
    cases j with
    | zero =>
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have hspec := (stepPair n (Fseq n)).2.2.1.1
      have hle : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact (lt_of_lt_of_le hspec hle).trans hN
    | succ k =>
      obtain ⟨n₀, hn₀⟩ := he_mem k
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine Filter.eventually_atTop.2 ⟨max n₀ N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have hmem : e k ∈ Fseq n := hF_mono (le_of_max_le_left hn) hn₀
      have hspec := (stepPair n (Fseq n)).2.2.1.2 (e k) hmem
      have hle : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_of_max_le_right hn) 1)
      exact (lt_of_lt_of_le hspec hle).trans hN
  let xM : ℕ → M := fun n ↦ πH ⟨xseq n, subset_closure (hxC n)⟩
  let yM : ℕ → M := fun n ↦ πH ⟨yseq n, subset_closure (hyC n)⟩
  let aM : M := πH ⟨a₀, subset_closure ha₀C⟩
  let bM : M := πH ⟨b₀, subset_closure hb₀C⟩
  have hxM_lim : Tendsto xM atTop (𝓝 aM) := tendsto_subtype_mk_of_val hx_lim
  have hyM_lim : Tendsto yM atTop (𝓝 bM) := tendsto_subtype_mk_of_val hy_lim
  have hmulM_lim : Tendsto (fun n ↦ xM n * yM n) atTop (𝓝 (aM * bM)) :=
    hxM_lim.mul hyM_lim
  have hcoord0 : Continuous (fun z : M ↦ z.val 0) :=
    (continuous_apply 0).comp continuous_subtypeVal
  have hval_lim : Tendsto (fun n ↦ (xM n * yM n).val 0) atTop (𝓝 ((aM * bM).val 0)) :=
    hcoord0.continuousAt.tendsto.comp hmulM_lim
  have hval_one : ∀ n, (xM n * yM n).val 0 = 1 := by
    intro n
    have hm : xM n * yM n = πH ⟨xseq n * yseq n,
        hH_mul _ (subset_closure (hxC n)) _ (subset_closure (hyC n))⟩ :=
      hπH_mul ⟨xseq n, subset_closure (hxC n)⟩ ⟨yseq n, subset_closure (hyC n)⟩
    rw [hm]
    exact (stepPair n (Fseq n)).2.2.2
  have hval_zero : (aM * bM).val 0 = 0 := by
    have hm : aM * bM = πH ⟨a₀ * b₀,
        hH_mul _ (subset_closure ha₀C) _ (subset_closure hb₀C)⟩ :=
      hπH_mul ⟨a₀, subset_closure ha₀C⟩ ⟨b₀, subset_closure hb₀C⟩
    rw [hm]
    exact hφ_ab rfl
  simp_rw [hval_one, hval_zero] at hval_lim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hval_lim
  norm_num at h10

/-- Join-semilattice formulation of **Lawson's theorem** (Gierz et al., Theorem VII-4.8):
every compact Hausdorff join-semilattice with separately continuous join has jointly continuous
join. -/
theorem ContinuousSup.of_compactSpace_t2_separatelyContinuousSup (L : Type*)
    [SemilatticeSup L] [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (hleft : ∀ b : L, Continuous (fun a : L ↦ a ⊔ b))
    (hright : ∀ a : L, Continuous (fun b : L ↦ a ⊔ b)) : ContinuousSup L := by
  let _ : CommSemigroup L :=
    { mul := (· ⊔ ·)
      mul_assoc := sup_assoc
      mul_comm := sup_comm }
  have _ : SeparatelyContinuousMul L := ⟨fun {a} ↦ hright a, fun {b} ↦ hleft b⟩
  have hmul : ContinuousMul L :=
    ContinuousMul.of_compactSpace_t2_separatelyContinuousMul_idempotent L sup_idem
  exact ⟨hmul.continuous_mul⟩

/-- Meet-semilattice formulation of **Lawson's theorem** (Gierz et al., Theorem VII-4.8):
every compact Hausdorff meet-semilattice with separately continuous meet has jointly continuous
meet. -/
theorem ContinuousInf.of_compactSpace_t2_separatelyContinuousInf (L : Type*)
    [SemilatticeInf L] [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (hleft : ∀ b : L, Continuous (fun a : L ↦ a ⊓ b))
    (hright : ∀ a : L, Continuous (fun b : L ↦ a ⊓ b)) : ContinuousInf L := by
  let _ : CommSemigroup L :=
    { mul := (· ⊓ ·)
      mul_assoc := inf_assoc
      mul_comm := inf_comm }
  have _ : SeparatelyContinuousMul L := ⟨fun {a} ↦ hright a, fun {b} ↦ hleft b⟩
  have hmul : ContinuousMul L :=
    ContinuousMul.of_compactSpace_t2_separatelyContinuousMul_idempotent L inf_idem
  exact ⟨hmul.continuous_mul⟩

end
