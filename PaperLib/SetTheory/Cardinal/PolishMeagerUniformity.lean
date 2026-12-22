module

public import PaperLib.SetTheory.Cardinal.MeagerUniformity
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Perfect

import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Baire.Perfect

/-!
# Lusin Schemes and Polish-Space Invariance of $\mathrm{non}(\mathcal{M})$

This module constructs a dense $G_\delta$ embedding of Baire space $\mathbb{N}^{\mathbb{N}}$
into every nonempty perfect Polish space via a Cantor–Lusin scheme and deduces that every
nonempty perfect Polish space admits a non-meager subset of cardinality `Cardinal.nonMeager`.

## Main declarations

- `TopologicalSpace.exists_dense_isGDelta_homeomorph_baire`: every nonempty perfect Polish space
  contains a dense $G_\delta$ subspace homeomorphic to Baire space `ℕ → ℕ`.
- `TopologicalSpace.exists_not_isMeagre_card_le_nonMeager_of_polish`: every nonempty perfect
  Polish space `X` admits a non-meager subset of cardinality
  `Cardinal.lift.{u, 0} Cardinal.nonMeager`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Damian Sobota, *A small remark on small-dimensional normed barrelled spaces*, arXiv:2511.13355
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Cardinal Topology

universe u

/-! ### Lusin schemes on nonempty perfect Polish spaces -/

namespace TopologicalSpace

section LusinScheme

private lemma exists_ne_mem_ball_of_perfectSpace {X : Type u} [MetricSpace X] [PerfectSpace X]
    (x : X) {δ : ℝ} (hδ : 0 < δ) : ∃ p ∈ Metric.ball x δ, p ≠ x := by
  have hnb : (𝓝[≠] x).NeBot := perfectSpace_iff_forall_not_isolated.mp inferInstance x
  have hmem : Metric.ball x δ ∩ ({x}ᶜ : Set X) ∈ 𝓝[≠] x :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)) self_mem_nhdsWithin
  obtain ⟨p, hp_ball, hp_ne⟩ := hnb.nonempty_of_mem hmem
  exact ⟨p, hp_ball, hp_ne⟩

private structure PartialBallCover {X : Type u} [MetricSpace X]
    (d : ℕ → X) (U : Set X) (ε : ℝ) (n : ℕ) where
  idx : Fin n → ℕ
  radius : Fin n → ℝ
  radius_pos : ∀ i, 0 < radius i
  radius_lt : ∀ i, radius i < ε
  subset_U : ∀ i, closure (Metric.ball (d (idx i)) (radius i)) ⊆ U
  disjoint : Pairwise fun i j ↦
    Disjoint (closure (Metric.ball (d (idx i)) (radius i)))
      (closure (Metric.ball (d (idx j)) (radius j)))
  rem_nonempty : (U \ ⋃ i, closure (Metric.ball (d (idx i)) (radius i))).Nonempty
  idx_min : ∀ (i : Fin n) (m : ℕ), m < idx i → d m ∈ U →
    ∃ j : Fin n, j < i ∧ d m ∈ closure (Metric.ball (d (idx j)) (radius j))
  idx_strictMono : StrictMono idx

private noncomputable def extendPartialBallCover {X : Type u} [MetricSpace X] [PerfectSpace X]
    {d : ℕ → X} (hd : DenseRange d) {U : Set X} (hUo : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (P : PartialBallCover d U ε n) :
    { Q : PartialBallCover d U ε (n + 1) //
      (∀ i, Q.idx i.castSucc = P.idx i) ∧ (∀ i, Q.radius i.castSucc = P.radius i) } := by
  classical
  let V : Set X := U \ ⋃ i, closure (Metric.ball (d (P.idx i)) (P.radius i))
  have hVo : IsOpen V :=
    hUo.sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
  have hex : ∃ m : ℕ, d m ∈ V := hd.exists_mem_open hVo P.rem_nonempty
  let m₀ : ℕ := Nat.find hex
  have hm₀V : d m₀ ∈ V := Nat.find_spec hex
  have hm₀_min : ∀ m < m₀, d m ∉ V := fun m hm ↦ Nat.find_min hex hm
  have hδ_ex : ∃ δ > 0, Metric.ball (d m₀) δ ⊆ V := Metric.isOpen_iff.mp hVo (d m₀) hm₀V
  let δ : ℝ := Classical.choose hδ_ex
  have hδ_pos : 0 < δ := (Classical.choose_spec hδ_ex).1
  have hδ_sub : Metric.ball (d m₀) δ ⊆ V := (Classical.choose_spec hδ_ex).2
  have hp_ex : ∃ p ∈ Metric.ball (d m₀) δ, p ≠ d m₀ :=
    exists_ne_mem_ball_of_perfectSpace (d m₀) hδ_pos
  let p : X := Classical.choose hp_ex
  have hp_ball : p ∈ Metric.ball (d m₀) δ := (Classical.choose_spec hp_ex).1
  have hp_ne : p ≠ d m₀ := (Classical.choose_spec hp_ex).2
  let r₀ : ℝ := min (ε / 2) (min (δ / 2) (dist (d m₀) p / 2))
  have hdist_pos : 0 < dist (d m₀) p := dist_pos.mpr hp_ne.symm
  have hr₀_pos : 0 < r₀ := by
    simp only [r₀, lt_min_iff]
    exact ⟨half_pos hε, half_pos hδ_pos, half_pos hdist_pos⟩
  have hr₀_lt_ε : r₀ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr₀_lt_δ : r₀ < δ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_pos)
  have hr₀_lt_dist : r₀ < dist (d m₀) p :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hdist_pos)
  have hcb_sub_V : Metric.closedBall (d m₀) r₀ ⊆ V :=
    (Metric.closedBall_subset_ball hr₀_lt_δ).trans hδ_sub
  have hcl_sub_V : closure (Metric.ball (d m₀) r₀) ⊆ V :=
    Metric.closure_ball_subset_closedBall.trans hcb_sub_V
  have hidx_lt : ∀ i : Fin n, P.idx i < m₀ := by
    intro i
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hmem : d (P.idx i) ∈ closure (Metric.ball (d (P.idx i)) (P.radius i)) :=
        subset_closure (Metric.mem_ball_self (P.radius_pos i))
      exact hm₀V.2 (mem_iUnion.mpr ⟨i, heq ▸ hmem⟩)
    · obtain ⟨j, -, hj⟩ := P.idx_min i m₀ hlt hm₀V.1
      exact hm₀V.2 (mem_iUnion.mpr ⟨j, hj⟩)
  refine ⟨
    { idx := Fin.snoc P.idx m₀
      radius := Fin.snoc P.radius r₀
      radius_pos := fun i ↦ Fin.lastCases (by simpa using hr₀_pos)
        (fun j ↦ by simpa using P.radius_pos j) i
      radius_lt := fun i ↦ Fin.lastCases (by simpa using hr₀_lt_ε)
        (fun j ↦ by simpa using P.radius_lt j) i
      subset_U := fun i ↦ Fin.lastCases
        (by simpa using hcl_sub_V.trans Set.sdiff_subset)
        (fun j ↦ by simpa using P.subset_U j) i
      disjoint := ?_
      rem_nonempty := ?_
      idx_min := ?_
      idx_strictMono := ?_ },
    fun i ↦ by simp [Fin.snoc_castSucc],
    fun i ↦ by simp [Fin.snoc_castSucc]⟩
  · intro i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j' =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact Set.disjoint_left.mpr fun x hx hxj ↦
          (hcl_sub_V hx).2 (mem_iUnion.mpr ⟨j', hxj⟩)
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact Set.disjoint_right.mpr fun x hx hxi ↦
          (hcl_sub_V hx).2 (mem_iUnion.mpr ⟨i', hxi⟩)
      | cast j' =>
        simp only [Fin.snoc_castSucc]
        exact P.disjoint (fun h ↦ hij (congrArg Fin.castSucc h))
  · refine ⟨p, (hδ_sub hp_ball).1, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      intro hpcl
      have hpcb : p ∈ Metric.closedBall (d m₀) r₀ := Metric.closure_ball_subset_closedBall hpcl
      rw [Metric.mem_closedBall, dist_comm] at hpcb
      exact not_lt_of_ge hpcb hr₀_lt_dist
    | cast j =>
      simp only [Fin.snoc_castSucc]
      intro hpcl
      exact (hδ_sub hp_ball).2 (mem_iUnion.mpr ⟨j, hpcl⟩)
  · intro i m hm hdmU
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last] at hm
      have hnotV : d m ∉ V := hm₀_min m hm
      have hmemU : d m ∈ ⋃ j, closure (Metric.ball (d (P.idx j)) (P.radius j)) := by
        by_contra hnot
        exact hnotV ⟨hdmU, hnot⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmemU
      exact ⟨j.castSucc, Fin.castSucc_lt_last j, by simpa using hj⟩
    | cast i' =>
      simp only [Fin.snoc_castSucc] at hm
      obtain ⟨j, hji, hj⟩ := P.idx_min i' m hm hdmU
      exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hji, by simpa using hj⟩
  · intro i j hij
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact hidx_lt i'
      | cast j' =>
        simp only [Fin.snoc_castSucc]
        exact P.idx_strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)

private lemma exists_disjoint_closedBall_dense_cover {X : Type u} [MetricSpace X]
    [SeparableSpace X] [PerfectSpace X] [Nonempty X] {U : Set X} (hUo : IsOpen U)
    (hUne : U.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℕ → X) (r : ℕ → ℝ),
      (∀ k, 0 < r k ∧ r k < ε) ∧
      (∀ k, closure (Metric.ball (c k) (r k)) ⊆ U) ∧
      Pairwise (fun j k ↦
        Disjoint (closure (Metric.ball (c j) (r j))) (closure (Metric.ball (c k) (r k)))) ∧
      U ⊆ closure (⋃ k, Metric.ball (c k) (r k)) := by
  obtain ⟨d, hd⟩ := exists_dense_seq X
  let base : PartialBallCover d U ε 0 :=
    { idx := Fin.elim0
      radius := Fin.elim0
      radius_pos := fun i ↦ i.elim0
      radius_lt := fun i ↦ i.elim0
      subset_U := fun i ↦ i.elim0
      disjoint := fun i ↦ i.elim0
      rem_nonempty := by simpa using hUne
      idx_min := fun i ↦ i.elim0
      idx_strictMono := fun i ↦ i.elim0 }
  let step : (n : ℕ) → PartialBallCover d U ε n :=
    Nat.rec base (fun _ P ↦ (extendPartialBallCover hd hUo hε P).val)
  have hstep_idx : ∀ (n : ℕ) (i : Fin n),
      (step (n + 1)).idx i.castSucc = (step n).idx i :=
    fun n i ↦ (extendPartialBallCover hd hUo hε (step n)).property.1 i
  have hstep_rad : ∀ (n : ℕ) (i : Fin n),
      (step (n + 1)).radius i.castSucc = (step n).radius i :=
    fun n i ↦ (extendPartialBallCover hd hUo hε (step n)).property.2 i
  have hstep_idx_le : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (step n).idx (Fin.castLE hmn i) = (step m).idx i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      exact (hstep_idx k (Fin.castLE hmk i)).trans (ih i)
  have hstep_rad_le : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (step n).radius (Fin.castLE hmn i) = (step m).radius i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      exact (hstep_rad k (Fin.castLE hmk i)).trans (ih i)
  let idxSeq : ℕ → ℕ := fun k ↦ (step (k + 1)).idx (Fin.last k)
  let c : ℕ → X := fun k ↦ d (idxSeq k)
  let r : ℕ → ℝ := fun k ↦ (step (k + 1)).radius (Fin.last k)
  have hidx_eq : ∀ {n k : ℕ} (hk : k < n), (step n).idx ⟨k, hk⟩ = idxSeq k := by
    intro n k hk
    have hcast : Fin.castLE hk (Fin.last k) = (⟨k, hk⟩ : Fin n) := Fin.ext rfl
    rw [← hcast]
    exact hstep_idx_le hk (Fin.last k)
  have hrad_eq : ∀ {n k : ℕ} (hk : k < n), (step n).radius ⟨k, hk⟩ = r k := by
    intro n k hk
    have hcast : Fin.castLE hk (Fin.last k) = (⟨k, hk⟩ : Fin n) := Fin.ext rfl
    rw [← hcast]
    exact hstep_rad_le hk (Fin.last k)
  have hidx_strictMono : StrictMono idxSeq := by
    intro j k hjk
    have hlt : (⟨j, hjk.trans (Nat.lt_succ_self k)⟩ : Fin (k + 1)) < Fin.last k := hjk
    have h := (step (k + 1)).idx_strictMono hlt
    rwa [hidx_eq (hjk.trans (Nat.lt_succ_self k))] at h
  refine ⟨c, r, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(step (k + 1)).radius_pos (Fin.last k), (step (k + 1)).radius_lt (Fin.last k)⟩
  · intro k
    exact (step (k + 1)).subset_U (Fin.last k)
  · intro j k hjk
    let N : ℕ := max j k + 1
    have hjN : j < N := Nat.lt_succ_of_le (le_max_left j k)
    have hkN : k < N := Nat.lt_succ_of_le (le_max_right j k)
    have hne : (⟨j, hjN⟩ : Fin N) ≠ ⟨k, hkN⟩ := fun h ↦ hjk (congrArg Fin.val h)
    have h := (step N).disjoint hne
    simpa [c, hidx_eq hjN, hidx_eq hkN, hrad_eq hjN, hrad_eq hkN] using h
  · have hd_cov : ∀ m : ℕ, d m ∈ U → d m ∈ closure (⋃ k, Metric.ball (c k) (r k)) := by
      intro m hdmU
      have hm_lt : m < idxSeq (m + 1) :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hidx_strictMono.id_le (m + 1))
      obtain ⟨j, -, hj⟩ := (step (m + 2)).idx_min (Fin.last (m + 1)) m hm_lt hdmU
      rw [hidx_eq j.isLt, hrad_eq j.isLt] at hj
      exact closure_mono (subset_iUnion (fun k ↦ Metric.ball (c k) (r k)) j.val) hj
    intro x hxU
    rw [mem_closure_iff]
    intro W hWo hxW
    obtain ⟨m, hdmU, hdmW⟩ := hd.exists_mem_open (hUo.inter hWo) ⟨x, hxU, hxW⟩
    have hcl := hd_cov m hdmU
    exact (mem_closure_iff.mp hcl) W hWo hdmW

private structure LusinLevel {X : Type u} [MetricSpace X] (n : ℕ) where
  set : (Fin n → ℕ) → Set X
  isOpen : ∀ s, IsOpen (set s)
  nonempty : ∀ s, (set s).Nonempty
  pairwise_disjoint : Pairwise fun s t ↦ Disjoint (closure (set s)) (closure (set t))
  dense_iUnion : Dense (⋃ s, set s)
  diam_bound : ∀ s, 0 < n → ∀ x ∈ set s, ∀ y ∈ set s, dist x y ≤ 2 * (1 / 2 : ℝ) ^ (n - 1)

private noncomputable def lusinStep {X : Type u} [MetricSpace X] [SeparableSpace X]
    [PerfectSpace X] [Nonempty X] (n : ℕ) (prev : LusinLevel (X := X) n) :
    { L : LusinLevel (X := X) (n + 1) // ∀ t, closure (L.set t) ⊆ prev.set (Fin.init t) } := by
  have hcover : ∀ s : Fin n → ℕ,
      ∃ (c : ℕ → X) (r : ℕ → ℝ),
        (∀ k, 0 < r k ∧ r k < (1 / 2 : ℝ) ^ n) ∧
        (∀ k, closure (Metric.ball (c k) (r k)) ⊆ prev.set s) ∧
        Pairwise (fun j k ↦
          Disjoint (closure (Metric.ball (c j) (r j))) (closure (Metric.ball (c k) (r k)))) ∧
        prev.set s ⊆ closure (⋃ k, Metric.ball (c k) (r k)) :=
    fun s ↦ exists_disjoint_closedBall_dense_cover (prev.isOpen s) (prev.nonempty s)
      (by positivity)
  let c : (Fin n → ℕ) → ℕ → X := fun s ↦ Classical.choose (hcover s)
  let r : (Fin n → ℕ) → ℕ → ℝ := fun s ↦ Classical.choose (Classical.choose_spec (hcover s))
  have hspec : ∀ s : Fin n → ℕ,
      (∀ k, 0 < r s k ∧ r s k < (1 / 2 : ℝ) ^ n) ∧
      (∀ k, closure (Metric.ball (c s k) (r s k)) ⊆ prev.set s) ∧
      Pairwise (fun j k ↦
        Disjoint (closure (Metric.ball (c s j) (r s j)))
          (closure (Metric.ball (c s k) (r s k)))) ∧
      prev.set s ⊆ closure (⋃ k, Metric.ball (c s k) (r s k)) :=
    fun s ↦ Classical.choose_spec (Classical.choose_spec (hcover s))
  let Lset : (Fin (n + 1) → ℕ) → Set X :=
    fun t ↦ Metric.ball (c (Fin.init t) (t (Fin.last n))) (r (Fin.init t) (t (Fin.last n)))
  have hsub : ∀ t, closure (Lset t) ⊆ prev.set (Fin.init t) :=
    fun t ↦ (hspec (Fin.init t)).2.1 (t (Fin.last n))
  refine ⟨⟨Lset, fun _ ↦ Metric.isOpen_ball,
    fun t ↦ ⟨c (Fin.init t) (t (Fin.last n)),
      Metric.mem_ball_self ((hspec (Fin.init t)).1 (t (Fin.last n))).1⟩,
    ?_, ?_, ?_⟩, hsub⟩
  · intro t₁ t₂ hne
    by_cases hinit : Fin.init t₁ = Fin.init t₂
    · have hlast : t₁ (Fin.last n) ≠ t₂ (Fin.last n) := by
        intro hlast
        apply hne
        rw [← Fin.snoc_init_self t₁, ← Fin.snoc_init_self t₂, hinit, hlast]
      have h := (hspec (Fin.init t₁)).2.2.1 hlast
      simpa [Lset, hinit] using h
    · exact (prev.pairwise_disjoint hinit).mono
        ((hsub t₁).trans subset_closure) ((hsub t₂).trans subset_closure)
  · have hsub_cl : (⋃ s, prev.set s) ⊆ closure (⋃ t, Lset t) := by
      refine iUnion_subset fun s ↦ (hspec s).2.2.2.trans (closure_mono ?_)
      refine iUnion_subset fun k ↦ ?_
      have heq : Lset (Fin.snoc s k) = Metric.ball (c s k) (r s k) := by
        simp [Lset]
      rw [← heq]
      exact subset_iUnion Lset (Fin.snoc s k)
    rw [dense_iff_closure_eq]
    exact eq_univ_of_univ_subset
      (prev.dense_iUnion.closure_eq ▸ closure_minimal hsub_cl isClosed_closure)
  · intro t _ x hx y hy
    have hr : r (Fin.init t) (t (Fin.last n)) < (1 / 2 : ℝ) ^ n :=
      ((hspec (Fin.init t)).1 (t (Fin.last n))).2
    have hxy : dist x y ≤ dist x (c (Fin.init t) (t (Fin.last n))) +
        dist (c (Fin.init t) (t (Fin.last n))) y := dist_triangle _ _ _
    have hx' : dist x (c (Fin.init t) (t (Fin.last n))) < (1 / 2 : ℝ) ^ n :=
      (Metric.mem_ball.mp hx).trans hr
    have hy' : dist (c (Fin.init t) (t (Fin.last n))) y < (1 / 2 : ℝ) ^ n := by
      rw [dist_comm]; exact (Metric.mem_ball.mp hy).trans hr
    simp only [Nat.add_sub_cancel]
    linarith

private theorem exists_dense_isGDelta_homeomorph_baire_of_completeMetric (X : Type u)
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [PerfectSpace X] [Nonempty X] :
    ∃ G : Set X, IsGδ G ∧ Dense G ∧ Nonempty ((ℕ → ℕ) ≃ₜ G) := by
  let base : LusinLevel (X := X) 0 :=
    { set := fun _ ↦ Set.univ
      isOpen := fun _ ↦ isOpen_univ
      nonempty := fun _ ↦ Set.univ_nonempty
      pairwise_disjoint := fun s t h ↦ (h (Subsingleton.elim s t)).elim
      dense_iUnion := by
        have h : (⋃ _ : Fin 0 → ℕ, (Set.univ : Set X)) = Set.univ :=
          iUnion_const Set.univ
        rw [h]; exact dense_univ
      diam_bound := fun _ h ↦ (Nat.lt_irrefl 0 h).elim }
  let lusin : (n : ℕ) → LusinLevel (X := X) n :=
    Nat.rec base (fun n prev ↦ (lusinStep n prev).val)
  have hclosure_sub : ∀ (n : ℕ) (t : Fin (n + 1) → ℕ),
      closure ((lusin (n + 1)).set t) ⊆ (lusin n).set (Fin.init t) :=
    fun n t ↦ (lusinStep n (lusin n)).property t
  let res : (ℕ → ℕ) → (n : ℕ) → Fin n → ℕ := fun α n i ↦ α i.val
  have hres_init : ∀ (α : ℕ → ℕ) (n : ℕ), Fin.init (res α (n + 1)) = res α n := fun _ _ ↦ rfl
  have hmono : ∀ (α : ℕ → ℕ) {n m : ℕ}, n ≤ m →
      (lusin m).set (res α m) ⊆ (lusin n).set (res α n) := by
    intro α n m hnm
    induction hnm with
    | refl => exact Subset.rfl
    | @step k hnk ih =>
      exact (subset_closure.trans (hclosure_sub k (res α (k + 1)))).trans ih
  let V : ℕ → Set X := fun n ↦ ⋃ s : Fin n → ℕ, (lusin n).set s
  let G : Set X := ⋂ n : ℕ, V n
  have hVo : ∀ n, IsOpen (V n) := fun n ↦ isOpen_iUnion (lusin n).isOpen
  have hGδ : IsGδ G := IsGδ.iInter_of_isOpen hVo
  have hG_dense : Dense G := dense_iInter_of_isOpen_nat hVo (fun n ↦ (lusin n).dense_iUnion)
  let pick : (ℕ → ℕ) → ℕ → X := fun α n ↦ ((lusin (n + 1)).nonempty (res α (n + 1))).some
  have hpick_mem : ∀ α n, pick α n ∈ (lusin (n + 1)).set (res α (n + 1)) :=
    fun α n ↦ ((lusin (n + 1)).nonempty (res α (n + 1))).some_mem
  have hcauchy : ∀ α : ℕ → ℕ, CauchySeq (pick α) := by
    intro α
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hm_mem : pick α m ∈ (lusin (N + 1)).set (res α (N + 1)) :=
      hmono α (Nat.add_le_add_right hm 1) (hpick_mem α m)
    have hk_mem : pick α k ∈ (lusin (N + 1)).set (res α (N + 1)) :=
      hmono α (Nat.add_le_add_right hk 1) (hpick_mem α k)
    have hd := (lusin (N + 1)).diam_bound (res α (N + 1)) (Nat.succ_pos N) _ hm_mem _ hk_mem
    simp only [Nat.add_sub_cancel] at hd
    linarith
  have hlim : ∀ α : ℕ → ℕ, ∃ x : X, Tendsto (pick α) atTop (𝓝 x) :=
    fun α ↦ cauchySeq_tendsto_of_complete (hcauchy α)
  let φ : (ℕ → ℕ) → X := fun α ↦ Classical.choose (hlim α)
  have hφ_tendsto : ∀ α, Tendsto (pick α) atTop (𝓝 (φ α)) :=
    fun α ↦ Classical.choose_spec (hlim α)
  have hφ_mem : ∀ α n, φ α ∈ (lusin n).set (res α n) := by
    intro α n
    have hev : ∀ᶠ m in atTop, pick α m ∈ closure ((lusin (n + 1)).set (res α (n + 1))) := by
      filter_upwards [eventually_ge_atTop n] with m hm
      exact subset_closure (hmono α (Nat.add_le_add_right hm 1) (hpick_mem α m))
    have hcl : φ α ∈ closure ((lusin (n + 1)).set (res α (n + 1))) :=
      isClosed_closure.mem_of_tendsto (hφ_tendsto α) hev
    exact hclosure_sub n (res α (n + 1)) hcl
  have hφ_mem_G : ∀ α, φ α ∈ G :=
    fun α ↦ mem_iInter.mpr fun n ↦ mem_iUnion.mpr ⟨res α n, hφ_mem α n⟩
  have hunique : ∀ {n : ℕ} {s t : Fin n → ℕ} {x : X},
      x ∈ (lusin n).set s → x ∈ (lusin n).set t → s = t := by
    intro n s t x hs ht
    by_contra hne
    exact Set.disjoint_left.mp ((lusin n).pairwise_disjoint hne)
      (subset_closure hs) (subset_closure ht)
  have hcode_ex : ∀ (x : G) (n : ℕ), ∃ s : Fin n → ℕ, x.val ∈ (lusin n).set s :=
    fun x n ↦ mem_iUnion.mp (mem_iInter.mp x.property n)
  let code : G → (n : ℕ) → Fin n → ℕ := fun x n ↦ Classical.choose (hcode_ex x n)
  have hcode_mem : ∀ (x : G) (n : ℕ), x.val ∈ (lusin n).set (code x n) :=
    fun x n ↦ Classical.choose_spec (hcode_ex x n)
  have hcode_init : ∀ (x : G) (n : ℕ), Fin.init (code x (n + 1)) = code x n := by
    intro x n
    have hx1 : x.val ∈ (lusin n).set (Fin.init (code x (n + 1))) :=
      hclosure_sub n (code x (n + 1)) (subset_closure (hcode_mem x (n + 1)))
    exact hunique hx1 (hcode_mem x n)
  let ψ : G → ℕ → ℕ := fun x n ↦ code x (n + 1) (Fin.last n)
  have hres_ψ : ∀ (x : G) (n : ℕ), res (ψ x) n = code x n := by
    intro x n
    induction n with
    | zero => exact Subsingleton.elim _ _
    | succ n ih =>
      rw [← Fin.snoc_init_self (code x (n + 1)), ← Fin.snoc_init_self (res (ψ x) (n + 1))]
      rw [hres_init, hcode_init, ih]
      rfl
  have hψ_mem : ∀ (x : G) (n : ℕ), x.val ∈ (lusin n).set (res (ψ x) n) :=
    fun x n ↦ hres_ψ x n ▸ hcode_mem x n
  let φG : (ℕ → ℕ) → G := fun α ↦ ⟨φ α, hφ_mem_G α⟩
  have hleft : Function.LeftInverse ψ φG := by
    intro α
    funext k
    have heq : res (ψ (φG α)) (k + 1) = res α (k + 1) :=
      hunique (hψ_mem (φG α) (k + 1)) (hφ_mem α (k + 1))
    exact congrFun heq (Fin.last k)
  have hright : Function.RightInverse ψ φG := by
    intro x
    apply Subtype.ext
    change φ (ψ x) = x.val
    have hdist_le : ∀ n : ℕ, dist (φ (ψ x)) x.val ≤ 2 * (1 / 2 : ℝ) ^ n := by
      intro n
      have hd := (lusin (n + 1)).diam_bound (res (ψ x) (n + 1)) (Nat.succ_pos n)
        _ (hφ_mem (ψ x) (n + 1)) _ (hψ_mem x (n + 1))
      simpa using hd
    have hdist_zero : dist (φ (ψ x)) x.val = 0 := by
      refine le_antisymm ?_ dist_nonneg
      by_contra hpos
      push Not at hpos
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hpos) (by norm_num : (1 / 2 : ℝ) < 1)
      linarith [hdist_le n]
    exact dist_eq_zero.mp hdist_zero
  have hφG_cont : Continuous φG := by
    refine Continuous.subtype_mk ?_ hφ_mem_G
    rw [continuous_iff_continuousAt]
    intro α
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    let W : Set (ℕ → ℕ) := ⋂ i : Fin (n + 1), (fun p : ℕ → ℕ ↦ p i.val) ⁻¹' {α i.val}
    have hWo : IsOpen W := isOpen_iInter_of_finite fun i ↦
      (isOpen_discrete ({α i.val} : Set ℕ)).preimage (continuous_apply i.val)
    have hαW : α ∈ W := mem_iInter.mpr fun _ ↦ rfl
    refine Filter.mem_of_superset (hWo.mem_nhds hαW) fun β hβ ↦ ?_
    have hres_eq : res β (n + 1) = res α (n + 1) := by
      funext i
      exact mem_iInter.mp hβ i
    have hd := (lusin (n + 1)).diam_bound (res α (n + 1)) (Nat.succ_pos n)
      _ (hres_eq ▸ hφ_mem β (n + 1)) _ (hφ_mem α (n + 1))
    simp only [Nat.add_sub_cancel] at hd
    exact hd.trans_lt (by linarith)
  have hψ_cont : Continuous ψ := by
    refine continuous_pi fun k ↦ ?_
    rw [continuous_def]
    intro S _
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    let s : Fin (k + 1) → ℕ := res (ψ x₀) (k + 1)
    let U : Set G := ((↑) : G → X) ⁻¹' (lusin (k + 1)).set s
    have hUo : IsOpen U := ((lusin (k + 1)).isOpen s).preimage continuous_subtypeVal
    have hx₀U : x₀ ∈ U := hψ_mem x₀ (k + 1)
    refine Filter.mem_of_superset (hUo.mem_nhds hx₀U) fun x hx ↦ ?_
    have heq : res (ψ x) (k + 1) = s := hunique (hψ_mem x (k + 1)) hx
    have hk : ψ x k = ψ x₀ k := congrFun heq (Fin.last k)
    change ψ x k ∈ S
    rw [hk]
    exact hx₀
  exact ⟨G, hGδ, hG_dense, ⟨⟨⟨φG, ψ, hleft, hright⟩, hφG_cont, hψ_cont⟩⟩⟩

/-- **Lusin-scheme theorem for perfect Polish spaces**: every nonempty perfect Polish space `X`
contains a dense $G_\delta$ subset `G` homeomorphic to Baire space `ℕ → ℕ`. -/
theorem exists_dense_isGDelta_homeomorph_baire (X : Type u) [TopologicalSpace X]
    [PolishSpace X] [PerfectSpace X] [Nonempty X] :
    ∃ G : Set X, IsGδ G ∧ Dense G ∧ Nonempty ((ℕ → ℕ) ≃ₜ G) := by
  let _ := upgradeIsCompletelyMetrizable X
  exact exists_dense_isGDelta_homeomorph_baire_of_completeMetric X

end LusinScheme

/-! ### Dense-subspace invariance of meagerness and Polish spaces -/

private lemma isNowhereDense_preimage_subtype_val_of_dense {X : Type u} [TopologicalSpace X]
    {Y : Set X} (hd : Dense Y) {F : Set X} (hF : IsNowhereDense F) :
    IsNowhereDense (((↑) : Y → X) ⁻¹' F) := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨W, hWo, hWU⟩ :=
    isOpen_induced_iff.mp (isOpen_interior (s := closure (((↑) : Y → X) ⁻¹' F)))
  have hyW : y.val ∈ W := by
    change y ∈ ((↑) : Y → X) ⁻¹' W
    rw [hWU]
    exact hy
  have hWY : W ∩ Y ⊆ closure F := by
    rintro x ⟨hxW, hxY⟩
    have hxcl : (⟨x, hxY⟩ : Y) ∈ closure (((↑) : Y → X) ⁻¹' F) := by
      refine interior_subset ?_
      rw [← hWU]
      exact hxW
    have hmem : x ∈ closure (((↑) : Y → X) '' (((↑) : Y → X) ⁻¹' F)) :=
      image_closure_subset_closure_image continuous_subtypeVal ⟨⟨x, hxY⟩, hxcl, rfl⟩
    exact closure_mono (image_preimage_subset _ _) hmem
  have hWcl : W ⊆ closure F := by
    have hsub : W ⊆ closure (W ∩ Y) := by
      intro x hx
      rw [mem_closure_iff]
      intro V hVo hxV
      obtain ⟨z, ⟨hzV, hzW⟩, hzY⟩ := hd.inter_open_nonempty (V ∩ W) (hVo.inter hWo) ⟨x, hxV, hx⟩
      exact ⟨z, hzV, hzW, hzY⟩
    exact hsub.trans ((closure_mono hWY).trans_eq closure_closure)
  have hWint : W ⊆ interior (closure F) := interior_maximal hWcl hWo
  rw [hF] at hWint
  exact hWint hyW

private lemma isMeagre_preimage_subtype_val_of_dense_aux {X : Type u} [TopologicalSpace X]
    {Y : Set X} (hd : Dense Y) {M : Set X} (hM : IsMeagre M) :
    IsMeagre (((↑) : Y → X) ⁻¹' M) := by
  rw [isMeagre_iff_countable_union_isNowhereDense] at hM ⊢
  obtain ⟨S, hSnwd, hSc, hMsub⟩ := hM
  refine ⟨(fun F : Set X ↦ ((↑) : Y → X) ⁻¹' F) '' S, ?_, hSc.image _, ?_⟩
  · rintro _ ⟨F, hFS, rfl⟩
    exact isNowhereDense_preimage_subtype_val_of_dense hd (hSnwd F hFS)
  · intro y hy
    obtain ⟨F, hFS, hyF⟩ := mem_sUnion.mp (hMsub hy)
    exact mem_sUnion.mpr ⟨((↑) : Y → X) ⁻¹' F, ⟨F, hFS, rfl⟩, hyF⟩

private lemma isMeagre_subtype_iff_image_val_aux {X : Type u} [TopologicalSpace X]
    {Y : Set X} (hd : Dense Y) (M : Set Y) :
    IsMeagre M ↔ IsMeagre (((↑) : Y → X) '' M) := by
  refine ⟨Topology.IsInducing.subtypeVal.isMeagre_image, fun h ↦ ?_⟩
  have hpre := isMeagre_preimage_subtype_val_of_dense_aux hd h
  rwa [Set.preimage_image_eq M Subtype.val_injective] at hpre

/-- Every nonempty perfect Polish space `X` contains a non-meager subset of cardinality
`Cardinal.lift.{u, 0} Cardinal.nonMeager`. -/
theorem exists_not_isMeagre_card_le_nonMeager_of_polish (X : Type u) [TopologicalSpace X]
    [PolishSpace X] [PerfectSpace X] [Nonempty X] :
    ∃ S : Set X, ¬ IsMeagre S ∧ #S = Cardinal.lift.{u, 0} Cardinal.nonMeager := by
  obtain ⟨G, -, hd, ⟨e⟩⟩ := exists_dense_isGDelta_homeomorph_baire X
  obtain ⟨S₀, hS₀, hcard₀⟩ := Cardinal.exists_not_isMeagre_card_eq_nonMeager
  let T : Set G := e '' S₀
  let S : Set X := ((↑) : G → X) '' T
  have hT_not_meagre : ¬ IsMeagre T := by
    intro hT
    have h' := e.symm.isInducing.isMeagre_image hT
    have heq : (e.symm : G → ℕ → ℕ) '' T = S₀ := by
      simp [T, ← Set.image_comp]
    exact hS₀ (heq ▸ h')
  have hS_not_meagre : ¬ IsMeagre S :=
    (isMeagre_subtype_iff_image_val_aux hd T).not.mp hT_not_meagre
  have hT_card : #T = Cardinal.lift.{u, 0} #S₀ := by
    have heq : Nonempty (S₀ ≃ T) := ⟨Equiv.Set.image e S₀ e.injective⟩
    have h := Cardinal.lift_mk_eq'.mpr heq
    simpa using h.symm
  have hS_card : #S = Cardinal.lift.{u, 0} Cardinal.nonMeager := by
    rw [Cardinal.mk_image_eq Subtype.val_injective, hT_card, hcard₀]
  exact ⟨S, hS_not_meagre, hS_card⟩

end TopologicalSpace

end
