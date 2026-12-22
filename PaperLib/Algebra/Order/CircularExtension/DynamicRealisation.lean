module

public import PaperLib.Algebra.Order.CircularExtension.AlgTranslation

/-!
# Tight Embeddings and Dynamic Realisations of Left- and Circularly Ordered Groups

This file constructs normalized tight embeddings and faithful dynamical realisations for countable
left-ordered groups with a central positive cofinal element and for countable circularly ordered
groups:

1. **Normalized tight embeddings**: for any countable left-ordered group `(G, <)` with a positive
   cofinal element `z`, `Group.tightEmbedding z` is a strictly increasing, unbounded embedding
   `G → ℝ` satisfying `t (z ^ k) = k`, `t (z ^ k * g) = k + t g`, and the gap-adjacency property
   (`Group.IsTightEmbedding`).
2. **Linear and lifted dynamic realisations**: left multiplication extends uniquely across
   complementary gaps to `Group.linearDynamicRealisationOfTight : G →* (ℝ ≃o ℝ)`. When `z` is
   central, this factors through `Group.liftDynamicRealisation : G →* Units CircleDeg1Lift`
   sending `z` to unit integer translation and matching `Group.algTranslationNumber z`.
3. **Circle dynamic realisation**: restricting `Group.liftDynamicRealisation` on the central
   extension `CircularExtension f` to `g ↦ ⟨0, g⟩` yields a faithful homomorphism
   `Order.Circular.circleDynamicRealisation f : G →* (UnitAddCircle ≃ₜ UnitAddCircle)` into
   orientation-preserving circle homeomorphisms whose Poincaré rotation number equals
   `Order.Circular.algRotationNumber f`.

## Main declarations

- `Group.IsAdjacent`, `Group.IsTightEmbedding`, `Group.intervalStageFun`,
  `Group.intervalTightFun`, `Group.intervalEnum`, `Group.tightEmbedding`,
  `Group.isTightEmbedding_tightEmbedding`.
- `Group.extendTightFun`, `Group.extendTightOrderIso`,
  `Group.linearDynamicRealisationOfTight`, `Group.linearDynamicRealisationOfTight_injective`,
  `Group.linearDynamicRealisationOfTight_no_global_fixed_points`.
- `Group.liftDynamicRealisation`, `Group.liftDynamicRealisation_injective`,
  `Group.unitTranslationNumber_liftDynamicRealisation`.
- `Order.Circular.circleDynamicRealisationLift`, `Order.Circular.circleDynamicRealisation`,
  `Order.Circular.circleDynamicRealisation_injective`,
  `Order.Circular.isOrientationPreservingCircleHomeo_circleDynamicRealisation`,
  `Order.Circular.circleRotationNumber_circleDynamicRealisation`.

## References

* Juan Alonso, Cristóbal Rivas, *Free product of bi-orderable group is bi-orderable: A simple
  dynamical proof*, arXiv:2606.13838 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function
open scoped Topology

namespace Group

section TightEmbeddingAndDynamicRealisation

/-- An adjacent pair `(α, β)` in a preordered type `G`: `α < β` with no element strictly between
`α` and `β`. -/
def IsAdjacent {G : Type*} [Preorder G] (α β : G) : Prop :=
  α < β ∧ ∀ γ : G, ¬ (α < γ ∧ γ < β)

/-- A strictly order-preserving map `t : G → ℝ` is a **tight embedding** if its image is
unbounded above and below and every bounded complementary gap `(u, v)` has endpoints `t α` and
`t β` for an adjacent pair `(α, β)` in `G`. -/
def IsTightEmbedding {G : Type*} [LinearOrder G] (t : G → ℝ) : Prop :=
  StrictMono t ∧
    (∀ y : ℝ, ∃ g : G, y < t g) ∧
    (∀ x : ℝ, ∃ g : G, t g < x) ∧
    (∀ u v : ℝ, u < v → u ∈ closure (Set.range t) → v ∈ closure (Set.range t) →
      Set.Ioo u v ∩ Set.range t = ∅ → ∃ α β : G, IsAdjacent α β ∧ u = t α ∧ v = t β)

/-- Recursive finite-stage midpoint embedding of a bounded countable linear order into `[0, 1]`. -/
noncomputable def intervalStageFun {I : Type*} [LinearOrder I] [BoundedOrder I]
    (u : ℕ → I) : ℕ → I → ℝ
  | 0, x => if x = ⊤ then 1 else 0
  | 1, x => if x = ⊤ then 1 else 0
  | k + 2, x =>
      let T := (Finset.range (k + 2)).image u
      let z := u (k + 2)
      if z ∈ T then intervalStageFun u (k + 1) x
      else if x = z then
        if hlo : (T.filter (· < z)).Nonempty then
          if hhi : (T.filter (z < ·)).Nonempty then
            (intervalStageFun u (k + 1) ((T.filter (· < z)).max' hlo) +
              intervalStageFun u (k + 1) ((T.filter (z < ·)).min' hhi)) / 2
          else intervalStageFun u (k + 1) x
        else intervalStageFun u (k + 1) x
      else intervalStageFun u (k + 1) x

/-- Tight midpoint embedding of a countable bounded linear order `I` into `[0, 1]`. -/
noncomputable def intervalTightFun {I : Type*} [LinearOrder I] [BoundedOrder I]
    (u : ℕ → I) (hu : Function.Surjective u) (x : I) : ℝ :=
  intervalStageFun u (Nat.find (hu x)) x

/-- Surjective enumeration of `[1, z]` placing `1` at `0` and `z` at `1`. -/
noncomputable def intervalEnum {G : Type*} [Group G] [Countable G] [LinearOrder G]
    (z : G) (hz1 : 1 < z) : ℕ → Set.Icc (1 : G) z
  | 0 => ⟨1, le_rfl, hz1.le⟩
  | 1 => ⟨z, hz1.le, le_rfl⟩
  | n + 2 =>
      let _ : Nonempty (Set.Icc (1 : G) z) := ⟨⟨1, le_rfl, hz1.le⟩⟩
      (exists_surjective_nat (Set.Icc (1 : G) z)).choose n

/-- `intervalEnum z hz1` surjects onto `Set.Icc 1 z`. -/
theorem intervalEnum_surjective {G : Type*} [Group G] [Countable G] [LinearOrder G]
    (z : G) (hz1 : 1 < z) : Function.Surjective (intervalEnum z hz1) := fun x ↦ by
  let _ : Nonempty (Set.Icc (1 : G) z) := ⟨⟨1, le_rfl, hz1.le⟩⟩
  obtain ⟨n, rfl⟩ := (exists_surjective_nat (Set.Icc (1 : G) z)).choose_spec x
  exact ⟨n + 2, rfl⟩

private lemma intervalStageFun_step_of_mem {I : Type*} [LinearOrder I] [BoundedOrder I]
    (u : ℕ → I) (k : ℕ) {x : I} (hx : x ∈ (Finset.range (k + 2)).image u) :
    intervalStageFun u (k + 2) x = intervalStageFun u (k + 1) x := by
  dsimp only [intervalStageFun]
  by_cases hz : u (k + 2) ∈ (Finset.range (k + 2)).image u
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
  · have hne : x ≠ u (k + 2) := fun hxz ↦ hz (hxz ▸ hx)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma intervalStageFun_step_new {I : Type*} [LinearOrder I] [BoundedOrder I]
    (u : ℕ → I) (k : ℕ) (hz : u (k + 2) ∉ (Finset.range (k + 2)).image u)
    (hlo : (((Finset.range (k + 2)).image u).filter (· < u (k + 2))).Nonempty)
    (hhi : (((Finset.range (k + 2)).image u).filter (u (k + 2) < ·)).Nonempty) :
    intervalStageFun u (k + 2) (u (k + 2)) =
      (intervalStageFun u (k + 1)
          ((((Finset.range (k + 2)).image u).filter (· < u (k + 2))).max' hlo) +
        intervalStageFun u (k + 1)
          ((((Finset.range (k + 2)).image u).filter (u (k + 2) < ·)).min' hhi)) / 2 := by
  dsimp only [intervalStageFun]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  simp only [hlo, hhi, ↓reduceDIte]

private lemma intervalStageFun_stabilizes {I : Type*} [LinearOrder I] [BoundedOrder I]
    (u : ℕ → I) {m n : ℕ} (hmn : m ≤ n) {x : I} (hx : x ∈ (Finset.range (m + 1)).image u) :
    intervalStageFun u n x = intervalStageFun u m x := by
  induction hmn with
  | refl => rfl
  | step hle ih =>
    rename_i k
    have hxk : x ∈ (Finset.range (k + 1)).image u :=
      Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hle)) hx
    cases k with
    | zero => exact ih
    | succ r => exact (intervalStageFun_step_of_mem u r hxk).trans ih

private lemma intervalStageFun_strictMonoOn {I : Type*} [LinearOrder I] [BoundedOrder I]
    (u : ℕ → I) (hu0 : u 0 = ⊥) (hu1 : u 1 = ⊤) (n : ℕ) :
    ∀ x ∈ (Finset.range (n + 1)).image u, ∀ y ∈ (Finset.range (n + 1)).image u,
      x < y → intervalStageFun u n x < intervalStageFun u n y := by
  induction n with
  | zero =>
    intro x hx y hy hxy
    simp only [Finset.mem_image, Finset.mem_range] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
    rw [show i = 0 by omega, show j = 0 by omega] at hxy; exact absurd hxy (lt_irrefl _)
  | succ k ih =>
    have ih_mono : ∀ a ∈ (Finset.range (k + 1)).image u, ∀ b ∈ (Finset.range (k + 1)).image u,
        a ≤ b → intervalStageFun u k a ≤ intervalStageFun u k b := fun a ha b hb hab ↦
      hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (ih a ha b hb h).le
    cases k with
    | zero =>
      intro x hx y hy hxy
      simp only [Finset.mem_image, Finset.mem_range] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
      have hij : i = 0 ∧ j = 1 := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact absurd hxy (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
        · rw [hu1, hu0] at hxy; exact absurd hxy (not_lt_of_ge le_top)
        · exact absurd hxy (lt_irrefl _)
      rw [hij.1, hij.2, hu0, hu1]
      have hne : (⊥ : I) ≠ ⊤ := fun h ↦ by
        have hlt := hxy; rw [hij.1, hij.2, hu0, hu1, h] at hlt; exact hlt.false
      simp [intervalStageFun, hne]
    | succ r =>
      set T : Finset I := (Finset.range (r + 2)).image u
      set z : I := u (r + 2)
      have hsucc : (Finset.range (r + 3)).image u = insert z T := by
        rw [Finset.range_add_one, Finset.image_insert]
      by_cases hz : z ∈ T
      · intro x hx y hy hxy
        rw [hsucc, Finset.insert_eq_self.mpr hz] at hx hy
        rw [intervalStageFun_step_of_mem u r hx, intervalStageFun_step_of_mem u r hy]
        exact ih x hx y hy hxy
      · have h0T : (⊥ : I) ∈ T := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hu0⟩
        have h1T : (⊤ : I) ∈ T := Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), hu1⟩
        have hlo : (T.filter (· < z)).Nonempty :=
          ⟨⊥, Finset.mem_filter.mpr ⟨h0T, lt_of_le_of_ne bot_le fun h ↦ hz (h ▸ h0T)⟩⟩
        have hhi : (T.filter (z < ·)).Nonempty :=
          ⟨⊤, Finset.mem_filter.mpr ⟨h1T, lt_of_le_of_ne le_top fun h ↦ hz (h.symm ▸ h1T)⟩⟩
        set a : I := (T.filter (· < z)).max' hlo
        set b : I := (T.filter (z < ·)).min' hhi
        have haT : a ∈ T := (Finset.mem_filter.mp (Finset.max'_mem _ hlo)).1
        have hbT : b ∈ T := (Finset.mem_filter.mp (Finset.min'_mem _ hhi)).1
        have hab_val : intervalStageFun u (r + 1) a < intervalStageFun u (r + 1) b := ih a haT b hbT
          ((Finset.mem_filter.mp (Finset.max'_mem _ hlo)).2.trans
            (Finset.mem_filter.mp (Finset.min'_mem _ hhi)).2)
        have hz_val : intervalStageFun u (r + 2) z =
            (intervalStageFun u (r + 1) a + intervalStageFun u (r + 1) b) / 2 :=
          intervalStageFun_step_new u r hz hlo hhi
        intro x hx y hy hxy
        rw [hsucc] at hx hy
        rcases Finset.mem_insert.mp hx with rfl | hxT <;>
          rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact absurd hxy (lt_irrefl _)
        · have hy_eq := intervalStageFun_step_of_mem u r hyT
          have hle_b := ih_mono b hbT y hyT (Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hyT, hxy⟩))
          rw [hz_val, hy_eq]; linarith
        · have hx_eq := intervalStageFun_step_of_mem u r hxT
          have hle_a := ih_mono x hxT a haT (Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hxT, hxy⟩))
          rw [hx_eq, hz_val]; linarith
        · rw [intervalStageFun_step_of_mem u r hxT, intervalStageFun_step_of_mem u r hyT]
          exact ih x hxT y hyT hxy

private lemma intervalTightFun_eq_stage {I : Type*} [LinearOrder I] [BoundedOrder I]
    (u : ℕ → I) (hu : Function.Surjective u) {N : ℕ} {x : I}
    (hx : x ∈ (Finset.range (N + 1)).image u) :
    intervalTightFun u hu x = intervalStageFun u N x := by
  have hm : Nat.find (hu x) ≤ N := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    exact (Nat.find_le (rfl : u m = u m)).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  exact (intervalStageFun_stabilizes u hm (Finset.mem_image.mpr
    ⟨Nat.find (hu x), Finset.mem_range.mpr (Nat.lt_succ_self _), Nat.find_spec (hu x)⟩)).symm

private lemma intervalTightFun_bot {I : Type*} [LinearOrder I] [BoundedOrder I]
    (u : ℕ → I) (hu : Function.Surjective u) (hu0 : u 0 = ⊥) (hne : (⊥ : I) ≠ ⊤) :
    intervalTightFun u hu ⊥ = 0 := by
  have h0 : Nat.find (hu ⊥) = 0 := (Nat.find_eq_iff (hu ⊥)).mpr ⟨hu0, fun m hm ↦ by omega⟩
  rw [intervalTightFun, h0, intervalStageFun, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma intervalTightFun_top {I : Type*} [LinearOrder I] [BoundedOrder I]
    (u : ℕ → I) (hu : Function.Surjective u) (hu0 : u 0 = ⊥) (hu1 : u 1 = ⊤)
    (hne : (⊥ : I) ≠ ⊤) : intervalTightFun u hu ⊤ = 1 := by
  have h1 : Nat.find (hu ⊤) = 1 := (Nat.find_eq_iff (hu ⊤)).mpr
    ⟨hu1, fun m hm ↦ by rw [show m = 0 by omega, hu0]; exact hne⟩
  rw [intervalTightFun, h1, intervalStageFun, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma intervalTightFun_strictMono {I : Type*} [LinearOrder I] [BoundedOrder I]
    (u : ℕ → I) (hu : Function.Surjective u) (hu0 : u 0 = ⊥) (hu1 : u 1 = ⊤) :
    StrictMono (intervalTightFun u hu) := fun x y hxy ↦ by
  obtain ⟨nx, hnx⟩ := hu x; obtain ⟨ny, hny⟩ := hu y
  set N := max nx ny
  have hxN : x ∈ (Finset.range (N + 1)).image u :=
    Finset.mem_image.mpr ⟨nx, Finset.mem_range.mpr (by omega), hnx⟩
  have hyN : y ∈ (Finset.range (N + 1)).image u :=
    Finset.mem_image.mpr ⟨ny, Finset.mem_range.mpr (by omega), hny⟩
  rw [intervalTightFun_eq_stage u hu hxN, intervalTightFun_eq_stage u hu hyN]
  exact intervalStageFun_strictMonoOn u hu0 hu1 N x hxN y hyN hxy

private lemma intervalTightFun_gap_adjacent {I : Type*} [LinearOrder I] [BoundedOrder I]
    (u : ℕ → I) (hu : Function.Surjective u) (hu0 : u 0 = ⊥) (hu1 : u 1 = ⊤)
    {s t : ℝ} (hst : s < t) (hs : s ∈ closure (Set.range (intervalTightFun u hu)))
    (ht : t ∈ closure (Set.range (intervalTightFun u hu)))
    (hdisj : Set.Ioo s t ∩ Set.range (intervalTightFun u hu) = ∅) :
    ∃ α β : I, IsAdjacent α β ∧ s = intervalTightFun u hu α ∧ t = intervalTightFun u hu β := by
  have hstrict := intervalTightFun_strictMono u hu hu0 hu1
  rw [Metric.mem_closure_iff] at hs ht
  obtain ⟨_, ⟨x₁, rfl⟩, hy₁⟩ := hs ((t - s) / 4) (by linarith)
  obtain ⟨_, ⟨x₂, rfl⟩, hy₂⟩ := ht ((t - s) / 4) (by linarith)
  rw [Real.dist_eq, abs_lt] at hy₁ hy₂
  obtain ⟨n₁, hn₁⟩ := hu x₁; obtain ⟨n₂, hn₂⟩ := hu x₂
  set N := max 1 (max n₁ n₂)
  set T : Finset I := (Finset.range (N + 1)).image u
  have hx₁T : x₁ ∈ T := Finset.mem_image.mpr ⟨n₁, Finset.mem_range.mpr (by omega), hn₁⟩
  have hx₂T : x₂ ∈ T := Finset.mem_image.mpr ⟨n₂, Finset.mem_range.mpr (by omega), hn₂⟩
  have hnot_Ioo : ∀ x : I, ¬ (s < intervalTightFun u hu x ∧ intervalTightFun u hu x < t) :=
    fun x hx ↦ Set.eq_empty_iff_forall_notMem.mp hdisj (intervalTightFun u hu x) ⟨hx, x, rfl⟩
  have hle_or_ge : ∀ x : I, intervalTightFun u hu x ≤ s ∨ t ≤ intervalTightFun u hu x := fun x ↦ by
    by_contra! hnot; exact hnot_Ioo x hnot
  have hx₁_le : intervalTightFun u hu x₁ ≤ s :=
    (hle_or_ge x₁).elim id fun h ↦ False.elim (by linarith)
  have hx₂_ge : t ≤ intervalTightFun u hu x₂ :=
    (hle_or_ge x₂).elim (fun h ↦ False.elim (by linarith)) id
  have hlo : (T.filter fun x ↦ intervalTightFun u hu x ≤ s).Nonempty :=
    ⟨x₁, Finset.mem_filter.mpr ⟨hx₁T, hx₁_le⟩⟩
  have hhi : (T.filter fun x ↦ t ≤ intervalTightFun u hu x).Nonempty :=
    ⟨x₂, Finset.mem_filter.mpr ⟨hx₂T, hx₂_ge⟩⟩
  set α : I := (T.filter fun x ↦ intervalTightFun u hu x ≤ s).max' hlo
  set β : I := (T.filter fun x ↦ t ≤ intervalTightFun u hu x).min' hhi
  have hαT : α ∈ T := (Finset.mem_filter.mp (Finset.max'_mem _ hlo)).1
  have hβT : β ∈ T := (Finset.mem_filter.mp (Finset.min'_mem _ hhi)).1
  have hαs : intervalTightFun u hu α ≤ s := (Finset.mem_filter.mp (Finset.max'_mem _ hlo)).2
  have hβt : t ≤ intervalTightFun u hu β := (Finset.mem_filter.mp (Finset.min'_mem _ hhi)).2
  have hα_ge : intervalTightFun u hu x₁ ≤ intervalTightFun u hu α :=
    hstrict.monotone (Finset.le_max' _ x₁ (Finset.mem_filter.mpr ⟨hx₁T, hx₁_le⟩))
  have hβ_le : intervalTightFun u hu β ≤ intervalTightFun u hu x₂ :=
    hstrict.monotone (Finset.min'_le _ x₂ (Finset.mem_filter.mpr ⟨hx₂T, hx₂_ge⟩))
  have hαβ : α < β := hstrict.lt_iff_lt.mp (by linarith)
  have hnoT : ∀ w ∈ T, ¬ (α < w ∧ w < β) := fun w hwT ⟨hαw, hwβ⟩ ↦
    (hle_or_ge w).elim
      (fun hws ↦ hαw.not_ge (Finset.le_max' _ w (Finset.mem_filter.mpr ⟨hwT, hws⟩)))
      (fun htw ↦ hwβ.not_ge (Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hwT, htw⟩)))
  have hadj : IsAdjacent α β := by
    refine ⟨hαβ, fun γ ⟨hαγ, hγβ⟩ ↦ ?_⟩
    have hm : ∃ m : ℕ, N < m ∧ α < u m ∧ u m < β := by
      obtain ⟨k, hk⟩ := hu γ
      have hk_gt : N < k := by
        by_contra! hk_le
        exact hnoT γ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hk⟩) ⟨hαγ, hγβ⟩
      exact ⟨k, hk_gt, hk ▸ hαγ, hk ▸ hγβ⟩
    set m₀ := Nat.find hm
    have hm₀ : N < m₀ ∧ α < u m₀ ∧ u m₀ < β := Nat.find_spec hm
    have hm₀_min : ∀ k < m₀, ¬ (N < k ∧ α < u k ∧ u k < β) := fun k hk ↦ Nat.find_min hm hk
    have hN_ge : 1 ≤ N := le_max_left _ _
    have hm₀_ge : 2 ≤ m₀ := by omega
    obtain ⟨r, hr⟩ : ∃ r : ℕ, m₀ = r + 2 := ⟨m₀ - 2, by omega⟩
    set Tm : Finset I := (Finset.range (r + 2)).image u
    have hT_sub : T ⊆ Tm :=
      Finset.image_subset_image (Finset.range_mono (by have h1 : N < m₀ := hm₀.1; omega))
    have hαTm : α ∈ Tm := hT_sub hαT
    have hβTm : β ∈ Tm := hT_sub hβT
    have hnoTm : ∀ w ∈ Tm, ¬ (α < w ∧ w < β) := fun w hwTm ⟨hαw, hwβ⟩ ↦ by
      obtain ⟨k, hk_range, rfl⟩ := Finset.mem_image.mp hwTm
      rcases le_or_gt k N with hkN | hkN
      · exact hnoT (u k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
          ⟨hαw, hwβ⟩
      · exact hm₀_min k (by rw [hr]; exact Finset.mem_range.mp hk_range) ⟨hkN, hαw, hwβ⟩
    have hum_not : u (r + 2) ∉ Tm := fun h ↦ hnoTm _ h (hr ▸ hm₀.2)
    have hlo_m : (Tm.filter (· < u (r + 2))).Nonempty :=
      ⟨α, Finset.mem_filter.mpr ⟨hαTm, (hr ▸ hm₀.2).1⟩⟩
    have hhi_m : (Tm.filter (u (r + 2) < ·)).Nonempty :=
      ⟨β, Finset.mem_filter.mpr ⟨hβTm, (hr ▸ hm₀.2).2⟩⟩
    have hmax_eq : (Tm.filter (· < u (r + 2))).max' hlo_m = α := by
      refine le_antisymm ?_ (Finset.le_max' _ α (Finset.mem_filter.mpr ⟨hαTm, (hr ▸ hm₀.2).1⟩))
      by_contra! hαa'
      exact hnoTm _ (Finset.mem_filter.mp (Finset.max'_mem _ hlo_m)).1
        ⟨hαa', (Finset.mem_filter.mp (Finset.max'_mem _ hlo_m)).2.trans (hr ▸ hm₀.2).2⟩
    have hmin_eq : (Tm.filter (u (r + 2) < ·)).min' hhi_m = β := by
      refine le_antisymm (Finset.min'_le _ β (Finset.mem_filter.mpr ⟨hβTm, (hr ▸ hm₀.2).2⟩)) ?_
      by_contra! hb'β
      exact hnoTm _ (Finset.mem_filter.mp (Finset.min'_mem _ hhi_m)).1
        ⟨(hr ▸ hm₀.2).1.trans (Finset.mem_filter.mp (Finset.min'_mem _ hhi_m)).2, hb'β⟩
    have hum_val : intervalTightFun u hu (u (r + 2)) =
        (intervalTightFun u hu α + intervalTightFun u hu β) / 2 := by
      rw [intervalTightFun_eq_stage u hu
          (Finset.mem_image.mpr ⟨r + 2, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩),
        intervalTightFun_eq_stage u hu hαTm, intervalTightFun_eq_stage u hu hβTm,
        intervalStageFun_step_new u r hum_not hlo_m hhi_m, hmax_eq, hmin_eq]
    exact hnot_Ioo (u (r + 2)) ⟨by linarith, by linarith⟩
  have hu_eq : s = intervalTightFun u hu α := by
    refine le_antisymm ?_ hαs
    by_contra! hlt_s
    obtain ⟨_, ⟨w, rfl⟩, hy'⟩ := hs ((s - intervalTightFun u hu α) / 2) (by linarith)
    rw [Real.dist_eq, abs_lt] at hy'
    have hαw : α < w := hstrict.lt_iff_lt.mp (by linarith)
    rcases le_or_gt w β with hwβ | hβw
    · rcases eq_or_lt_of_le hwβ with rfl | hlt_β
      · linarith
      · exact hadj.2 w ⟨hαw, hlt_β⟩
    · have hval := hstrict hβw; linarith
  have hv_eq : t = intervalTightFun u hu β := by
    refine le_antisymm hβt ?_
    by_contra! hlt_t
    obtain ⟨_, ⟨w, rfl⟩, hy'⟩ := ht ((intervalTightFun u hu β - t) / 2) (by linarith)
    rw [Real.dist_eq, abs_lt] at hy'
    have hwβ : w < β := hstrict.lt_iff_lt.mp (by linarith)
    rcases le_or_gt α w with hαw | hwα
    · rcases eq_or_lt_of_le hαw with rfl | hlt_α
      · linarith
      · exact hadj.2 w ⟨hlt_α, hwβ⟩
    · have hval := hstrict hwα; linarith
  exact ⟨α, β, hadj, hu_eq, hv_eq⟩

/-- Remainder of `g` modulo `z` lies in `[1, z]`. -/
theorem tightEmbedding_rem_mem {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]
    {z : G} (hz1 : 1 < z) (hzc : IsCofinal z) (g : G) :
    z ^ (-cofinalFloor z g) * g ∈ Set.Icc (1 : G) z :=
  ⟨by
      have h := zpow_cofinalFloor_le hz1 hzc (z ^ (-cofinalFloor z g) * g)
      rwa [cofinalFloor_zpow_mul hz1 hzc, neg_add_cancel, zpow_zero] at h,
    by
      have h := lt_zpow_cofinalFloor_add_one hz1 hzc (z ^ (-cofinalFloor z g) * g)
      rw [cofinalFloor_zpow_mul hz1 hzc, neg_add_cancel, zero_add, zpow_one] at h
      exact h.le⟩

/-- Canonical normalized tight embedding of a countable left-ordered group `(G, <)` with a
positive cofinal element `z`, mapping `z ^ k * r` (`1 ≤ r < z`) to `k + s(r)` where
`s : [1, z] → [0, 1]` is `intervalTightFun`. -/
noncomputable def tightEmbedding {G : Type*} [Group G] [Countable G] [LinearOrder G]
    [MulLeftMono G] (z : G) (hz1 : 1 < z) (hzc : IsCofinal z) (g : G) : ℝ :=
  let _ : Fact ((1 : G) ≤ z) := ⟨hz1.le⟩
  (cofinalFloor z g : ℝ) +
    intervalTightFun (intervalEnum z hz1) (intervalEnum_surjective z hz1)
      ⟨z ^ (-cofinalFloor z g) * g, tightEmbedding_rem_mem hz1 hzc g⟩

/-- Left-shift equivariance of `Group.tightEmbedding`:
`tightEmbedding z hz1 hzc (z ^ k * g) = k + tightEmbedding z hz1 hzc g`. -/
@[simp, grind =] theorem tightEmbedding_zpow_mul {G : Type*} [Group G] [Countable G]
    [LinearOrder G] [MulLeftMono G] (z : G) (hz1 : 1 < z) (hzc : IsCofinal z) (k : ℤ) (g : G) :
    tightEmbedding z hz1 hzc (z ^ k * g) = (k : ℝ) + tightEmbedding z hz1 hzc g := by
  let _ : Fact ((1 : G) ≤ z) := ⟨hz1.le⟩
  dsimp only [tightEmbedding]
  have hfl : cofinalFloor z (z ^ k * g) = k + cofinalFloor z g :=
    cofinalFloor_zpow_mul hz1 hzc k g
  have hval : z ^ (-cofinalFloor z (z ^ k * g)) * (z ^ k * g) = z ^ (-cofinalFloor z g) * g := by
    rw [hfl, neg_add, zpow_add]; group
  have hsub : (⟨z ^ (-(cofinalFloor z (z ^ k * g))) * (z ^ k * g),
      tightEmbedding_rem_mem hz1 hzc (z ^ k * g)⟩ : Set.Icc (1 : G) z) =
      ⟨z ^ (-cofinalFloor z g) * g, tightEmbedding_rem_mem hz1 hzc g⟩ := Subtype.ext hval
  rw [hsub, hfl]; push_cast; ring

/-- Normalization of `tightEmbedding`: `tightEmbedding z hz1 hzc (z ^ k) = k`. -/
@[simp, grind =] theorem tightEmbedding_zpow {G : Type*} [Group G] [Countable G] [LinearOrder G]
    [MulLeftMono G] (z : G) (hz1 : 1 < z) (hzc : IsCofinal z) (k : ℤ) :
    tightEmbedding z hz1 hzc (z ^ k) = (k : ℝ) := by
  let _ : Fact ((1 : G) ≤ z) := ⟨hz1.le⟩
  have h1 : (⊥ : Set.Icc (1 : G) z) ≠ (⊤ : Set.Icc (1 : G) z) := fun h ↦
    hz1.ne (congrArg Subtype.val h)
  have hfl1 : cofinalFloor z (1 : G) = 0 := cofinalFloor_one hz1 hzc
  have hbot : (⟨z ^ (-(cofinalFloor z (1 : G))) * 1,
      tightEmbedding_rem_mem hz1 hzc 1⟩ : Set.Icc (1 : G) z) = ⊥ :=
    Subtype.ext (by change z ^ (-(cofinalFloor z (1 : G))) * 1 = 1; rw [hfl1]; simp)
  have hzero : tightEmbedding z hz1 hzc 1 = 0 := by
    dsimp only [tightEmbedding]
    rw [hbot, hfl1, Int.cast_zero, zero_add]
    exact intervalTightFun_bot (intervalEnum z hz1) (intervalEnum_surjective z hz1) rfl h1
  simpa [hzero] using tightEmbedding_zpow_mul z hz1 hzc k 1

/-- Basepoint normalization: `tightEmbedding z hz1 hzc 1 = 0`. -/
@[simp, grind =] theorem tightEmbedding_one {G : Type*} [Group G] [Countable G] [LinearOrder G]
    [MulLeftMono G] (z : G) (hz1 : 1 < z) (hzc : IsCofinal z) :
    tightEmbedding z hz1 hzc 1 = 0 := by
  simpa using tightEmbedding_zpow z hz1 hzc 0

private lemma isAdjacent_zpow_mul_iff {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]
    {z α β : G} (k : ℤ) : IsAdjacent (z ^ k * α) (z ^ k * β) ↔ IsAdjacent α β :=
  ⟨fun ⟨hlt, hno⟩ ↦ ⟨(mul_lt_mul_iff_left _).mp hlt, fun γ ⟨h1, h2⟩ ↦
      hno (z ^ k * γ) ⟨(mul_lt_mul_iff_left _).mpr h1, (mul_lt_mul_iff_left _).mpr h2⟩⟩,
    fun ⟨hlt, hno⟩ ↦ ⟨(mul_lt_mul_iff_left _).mpr hlt, fun γ ⟨h1, h2⟩ ↦
      hno (z ^ (-k) * γ) ⟨by simpa [zpow_neg] using (mul_lt_mul_iff_left (z ^ (-k))).mpr h1,
        by simpa [zpow_neg] using (mul_lt_mul_iff_left (z ^ (-k))).mpr h2⟩⟩⟩

/-- **Normalized Tight Embedding Theorem**: for any countable left-ordered group `(G, <)` with a
positive cofinal element `z`, `tightEmbedding z hz1 hzc` is a tight embedding with
`t (z ^ k) = k` and `t (z ^ k * g) = k + t g`. -/
theorem isTightEmbedding_tightEmbedding {G : Type*} [Group G] [Countable G] [LinearOrder G]
    [MulLeftMono G] (z : G) (hz1 : 1 < z) (hzc : IsCofinal z) :
    IsTightEmbedding (tightEmbedding z hz1 hzc) := by
  let _ : Fact ((1 : G) ≤ z) := ⟨hz1.le⟩
  set u := intervalEnum z hz1
  set hu := intervalEnum_surjective z hz1
  have hne_bt : (⊥ : Set.Icc (1 : G) z) ≠ (⊤ : Set.Icc (1 : G) z) := fun h ↦
    hz1.ne (congrArg Subtype.val h)
  have hus : StrictMono (intervalTightFun u hu) := intervalTightFun_strictMono u hu rfl rfl
  have hubot : intervalTightFun u hu ⊥ = 0 := intervalTightFun_bot u hu rfl hne_bt
  have hutop : intervalTightFun u hu ⊤ = 1 := intervalTightFun_top u hu rfl rfl hne_bt
  let rem : G → Set.Icc (1 : G) z := fun g ↦
    ⟨z ^ (-cofinalFloor z g) * g, tightEmbedding_rem_mem hz1 hzc g⟩
  have ht_eq : ∀ g : G, tightEmbedding z hz1 hzc g =
      (cofinalFloor z g : ℝ) + intervalTightFun u hu (rem g) := fun _ ↦ rfl
  have hrem_lt : ∀ g : G, rem g < ⊤ := fun g ↦ Subtype.mk_lt_mk.mpr (by
    have h := lt_zpow_cofinalFloor_add_one hz1 hzc (z ^ (-cofinalFloor z g) * g)
    rwa [cofinalFloor_zpow_mul hz1 hzc, neg_add_cancel, zero_add, zpow_one] at h)
  have hstrict : StrictMono (tightEmbedding z hz1 hzc) := fun g h hgh ↦ by
    rcases eq_or_lt_of_le (cofinalFloor_mono hz1 hzc hgh.le) with heq | hlt
    · have hrg_lt : rem g < rem h := Subtype.mk_lt_mk.mpr (by
        show z ^ (-cofinalFloor z g) * g < z ^ (-cofinalFloor z h) * h
        rw [← heq]; exact (mul_lt_mul_iff_left _).mpr hgh)
      have hsu := hus hrg_lt
      rw [ht_eq g, ht_eq h, heq]; linarith
    · have hstep : (cofinalFloor z g : ℝ) + 1 ≤ cofinalFloor z h := by
        exact_mod_cast Int.add_one_le_iff.mpr hlt
      have hg_lt := (hus (hrem_lt g)).trans_eq hutop
      have hh_ge := hubot.symm.trans_le (hus.monotone (bot_le : ⊥ ≤ rem h))
      rw [ht_eq g, ht_eq h]; linarith
  have hub_above : ∀ y : ℝ, ∃ g : G, y < tightEmbedding z hz1 hzc g := fun y ↦ by
    obtain ⟨k, hk⟩ := exists_int_gt y; exact ⟨z ^ k, by rw [tightEmbedding_zpow]; exact hk⟩
  have hub_below : ∀ x : ℝ, ∃ g : G, tightEmbedding z hz1 hzc g < x := fun x ↦ by
    obtain ⟨k, hk⟩ := exists_int_gt (-x)
    exact ⟨z ^ (-k), by rw [tightEmbedding_zpow]; push_cast; linarith⟩
  refine ⟨hstrict, hub_above, hub_below, fun u₀ v₀ huv hu₀ hv₀ hdisj ↦ ?_⟩
  set k : ℤ := ⌊u₀⌋
  have hk_le : (k : ℝ) ≤ u₀ := Int.floor_le u₀
  have hv₀_le : v₀ ≤ (k : ℝ) + 1 := by
    by_contra! hgt
    exact Set.eq_empty_iff_forall_notMem.mp hdisj _
      ⟨⟨by rw [tightEmbedding_zpow]; push_cast; exact Int.lt_floor_add_one u₀,
        by rw [tightEmbedding_zpow]; push_cast; exact hgt⟩, z ^ (k + 1), rfl⟩
  have hus_eval : ∀ r : Set.Icc (1 : G) z, (k : ℝ) + intervalTightFun u hu r =
      tightEmbedding z hz1 hzc (if r = ⊤ then z ^ k * z else z ^ k * r.val) := fun r ↦ by
    by_cases htop : r = ⊤
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd htop h, htop, hutop,
        show z ^ k * z = z ^ (k + 1) by rw [zpow_add_one], tightEmbedding_zpow]
      push_cast; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htop, tightEmbedding_zpow_mul z hz1 hzc]
      have hr_lt : r.val < z := Subtype.mk_lt_mk.mp (lt_of_le_of_ne le_top htop)
      have hfl0 : cofinalFloor z r.val = 0 := (cofinalFloor_eq_iff hz1 hzc).mpr
        ⟨by simpa using r.property.1, by simpa using hr_lt⟩
      have hrem_r : rem r.val = r := by ext; simp [rem, hfl0]
      rw [ht_eq r.val, hrem_r, hfl0, Int.cast_zero, zero_add]
  have hcl_sub : ∀ w ∈ closure (Set.range (tightEmbedding z hz1 hzc)),
      (k : ℝ) ≤ w → w ≤ (k : ℝ) + 1 →
      w - (k : ℝ) ∈ closure (Set.range (intervalTightFun u hu)) := fun w hw hwk hw1 ↦ by
    rw [Metric.mem_closure_iff] at hw ⊢
    intro ε hε
    obtain ⟨_, ⟨g, rfl⟩, hy⟩ := hw (min ε (1 / 2)) (lt_min hε (by norm_num))
    rw [Real.dist_eq, abs_lt] at hy
    have hmin_le : min ε (1 / 2) ≤ ε := min_le_left _ _
    set m := cofinalFloor z g with hm_def
    have hgm_ge : (m : ℝ) ≤ tightEmbedding z hz1 hzc g := by
      rw [ht_eq g, ← hm_def]; linarith [hubot.symm.trans_le (hus.monotone (bot_le : ⊥ ≤ rem g))]
    have hgm_lt : tightEmbedding z hz1 hzc g < (m : ℝ) + 1 := by
      rw [ht_eq g, ← hm_def]; linarith [(hus (hrem_lt g)).trans_eq hutop]
    rcases lt_trichotomy m k with hmk | hmk | hkm
    · have hm1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hmk
      refine ⟨0, ⟨⊥, hubot⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    · refine ⟨intervalTightFun u hu (rem g), ⟨rem g, rfl⟩, ?_⟩
      have hge : tightEmbedding z hz1 hzc g = (k : ℝ) + intervalTightFun u hu (rem g) := by
        rw [ht_eq g, ← hm_def, hmk]
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    · have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkm
      refine ⟨1, ⟨⊤, hutop⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hdisj_sub :
      Set.Ioo (u₀ - (k : ℝ)) (v₀ - (k : ℝ)) ∩ Set.range (intervalTightFun u hu) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro s ⟨⟨hs1, hs2⟩, r, rfl⟩
    exact Set.eq_empty_iff_forall_notMem.mp hdisj _
      ⟨⟨by rw [← hus_eval r]; linarith, by rw [← hus_eval r]; linarith⟩, _, rfl⟩
  obtain ⟨α', β', hadj', hu', hv'⟩ := intervalTightFun_gap_adjacent u hu rfl rfl
    (by linarith : u₀ - (k : ℝ) < v₀ - (k : ℝ))
    (hcl_sub u₀ hu₀ hk_le (by linarith)) (hcl_sub v₀ hv₀ (by linarith) hv₀_le) hdisj_sub
  have hα_ne_top : α' ≠ ⊤ := fun h ↦ by have hval := hutop ▸ h ▸ hu'; linarith
  refine ⟨z ^ k * α'.val, if β' = ⊤ then z ^ k * z else z ^ k * β'.val, ?_, ?_, ?_⟩
  · by_cases hβtop : β' = ⊤
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβtop h, isAdjacent_zpow_mul_iff]
      exact ⟨Subtype.mk_lt_mk.mp (lt_of_le_of_ne le_top hα_ne_top), fun γ ⟨h1, h2⟩ ↦
        hadj'.2 ⟨γ, α'.property.1.trans h1.le, h2.le⟩
          ⟨Subtype.mk_lt_mk.mpr h1, Subtype.mk_lt_mk.mpr (hβtop ▸ h2)⟩⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβtop, isAdjacent_zpow_mul_iff]
      exact ⟨Subtype.mk_lt_mk.mp hadj'.1, fun γ ⟨h1, h2⟩ ↦
        hadj'.2 ⟨γ, α'.property.1.trans h1.le, h2.le.trans β'.property.2⟩
          ⟨Subtype.mk_lt_mk.mpr h1, Subtype.mk_lt_mk.mpr h2⟩⟩
  · have h := (congrArg ((k : ℝ) + ·) hu').trans (hus_eval α')
    rw [ite_eq_right_iff.mpr fun htop ↦ absurd htop hα_ne_top] at h; linarith
  · have h := (congrArg ((k : ℝ) + ·) hv').trans (hus_eval β'); linarith

private noncomputable def gapLeft {G : Type*} (t : G → ℝ) (x : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ γ : G, t γ ≤ x ∧ y = t γ}

private noncomputable def gapRight {G : Type*} (t : G → ℝ) (x : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ δ : G, x ≤ t δ ∧ y = t δ}

private lemma gapLeft_le {G : Type*} [LinearOrder G] {t : G → ℝ} (ht : IsTightEmbedding t)
    (x : ℝ) : gapLeft t x ≤ x := by
  obtain ⟨γ, hγ⟩ := ht.2.2.1 x
  exact csSup_le ⟨t γ, ⟨γ, hγ.le, rfl⟩⟩ fun _ ⟨_, hle, hy⟩ ↦ hy ▸ hle

private lemma le_gapRight {G : Type*} [LinearOrder G] {t : G → ℝ} (ht : IsTightEmbedding t)
    (x : ℝ) : x ≤ gapRight t x := by
  obtain ⟨δ, hδ⟩ := ht.2.1 x
  exact le_csInf ⟨t δ, ⟨δ, hδ.le, rfl⟩⟩ fun _ ⟨_, hle, hy⟩ ↦ hy ▸ hle

private lemma gapLeft_mem_closure {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) (x : ℝ) : gapLeft t x ∈ closure (Set.range t) := by
  obtain ⟨γ, hγ⟩ := ht.2.2.1 x
  have hsub : {y : ℝ | ∃ η : G, t η ≤ x ∧ y = t η} ⊆ closure (Set.range t) := by
    rintro y ⟨η, _, rfl⟩; exact subset_closure ⟨η, rfl⟩
  exact closure_minimal hsub isClosed_closure
    (csSup_mem_closure ⟨t γ, ⟨γ, hγ.le, rfl⟩⟩ ⟨x, fun _ ⟨_, hle, hy⟩ ↦ hy ▸ hle⟩)

private lemma gapRight_mem_closure {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) (x : ℝ) : gapRight t x ∈ closure (Set.range t) := by
  obtain ⟨δ, hδ⟩ := ht.2.1 x
  have hsub : {y : ℝ | ∃ η : G, x ≤ t η ∧ y = t η} ⊆ closure (Set.range t) := by
    rintro y ⟨η, _, rfl⟩; exact subset_closure ⟨η, rfl⟩
  exact closure_minimal hsub isClosed_closure
    (csInf_mem_closure ⟨t δ, ⟨δ, hδ.le, rfl⟩⟩ ⟨x, fun _ ⟨_, hle, hy⟩ ↦ hy ▸ hle⟩)

private lemma exists_adjacent_gap_of_gapLeft_lt_gapRight {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) {x : ℝ} (hlt : gapLeft t x < gapRight t x) :
    ∃ α β : G, IsAdjacent α β ∧ gapLeft t x = t α ∧ gapRight t x = t β := by
  refine ht.2.2.2 _ _ hlt (gapLeft_mem_closure ht x) (gapRight_mem_closure ht x) ?_
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨⟨hy1, hy2⟩, η, rfl⟩
  rcases le_or_gt (t η) x with hle | hlt'
  · exact hy1.not_ge (le_csSup ⟨x, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩ ⟨η, hle, rfl⟩)
  · exact hy2.not_ge (csInf_le ⟨x, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩ ⟨η, hlt'.le, rfl⟩)

private lemma gapLeft_eq_of_strict_gap {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) {α β : G} (hadj : IsAdjacent α β) {x : ℝ}
    (hax : t α < x) (hxb : x < t β) : gapLeft t x = t α ∧ gapRight t x = t β := by
  refine ⟨le_antisymm ?_ (le_csSup ⟨x, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩ ⟨α, hax.le, rfl⟩),
    le_antisymm (csInf_le ⟨x, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩ ⟨β, hxb.le, rfl⟩) ?_⟩
  · refine csSup_le ⟨t α, ⟨α, hax.le, rfl⟩⟩ ?_
    rintro _ ⟨γ, hγx, rfl⟩
    by_contra! hαγ
    exact hadj.2 γ ⟨ht.1.lt_iff_lt.mp hαγ, ht.1.lt_iff_lt.mp (hγx.trans_lt hxb)⟩
  · refine le_csInf ⟨t β, ⟨β, hxb.le, rfl⟩⟩ ?_
    rintro _ ⟨δ, hxδ, rfl⟩
    by_contra! hδβ
    exact hadj.2 δ ⟨ht.1.lt_iff_lt.mp (hax.trans_le hxδ), ht.1.lt_iff_lt.mp hδβ⟩

private lemma gapLeft_eq_self_of_no_strict_gap {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) {x : ℝ}
    (hno : ¬ ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < x ∧ x < t p.2) :
    gapLeft t x = x ∧ gapRight t x = x := by
  have hle : gapLeft t x ≤ x := gapLeft_le ht x
  have hge : x ≤ gapRight t x := le_gapRight ht x
  have heq : gapLeft t x = gapRight t x := by
    refine le_antisymm (hle.trans hge) ?_
    by_contra! hlt
    obtain ⟨α, β, hadj, hgl, hgr⟩ := exists_adjacent_gap_of_gapLeft_lt_gapRight ht hlt
    rcases eq_or_lt_of_le (hgl ▸ hle : t α ≤ x) with rfl | hax_lt
    · have h1 : gapRight t (t α) ≤ t α :=
        csInf_le ⟨t α, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩ ⟨α, le_rfl, rfl⟩
      linarith
    · rcases eq_or_lt_of_le (hgr ▸ hge : x ≤ t β) with rfl | hxb_lt
      · have h1 : t β ≤ gapLeft t (t β) :=
          le_csSup ⟨t β, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩ ⟨β, le_rfl, rfl⟩
        linarith
      · exact hno ⟨⟨α, β⟩, hadj, hax_lt, hxb_lt⟩
  exact ⟨le_antisymm hle (heq ▸ hge), le_antisymm (heq ▸ hle) hge⟩

private lemma exists_emb_btwn_of_no_strict_gap {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) {u v : ℝ} (huv : u < v)
    (hno : ∀ p : G × G, IsAdjacent p.1 p.2 → ¬ (t p.1 < u ∧ u < t p.2))
    (hno' : ∀ p : G × G, IsAdjacent p.1 p.2 → ¬ (t p.1 ≤ u ∧ v ≤ t p.2)) :
    ∃ η : G, u < t η ∧ t η < v := by
  by_contra! hnone
  have hno_u : ¬ ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < u ∧ u < t p.2 :=
    fun ⟨p, hp1, hp2⟩ ↦ hno p hp1 hp2
  have hgr_u : gapRight t u = u := (gapLeft_eq_self_of_no_strict_gap ht hno_u).2
  have hv_le : v ≤ gapRight t u := by
    refine le_csInf (by obtain ⟨δ, hδ⟩ := ht.2.1 u; exact ⟨t δ, ⟨δ, hδ.le, rfl⟩⟩) ?_
    rintro _ ⟨δ, huδ, rfl⟩
    rcases eq_or_lt_of_le huδ with heq | hlt
    · exact False.elim (by
        have hlt_gr : u < gapRight t ((u + v) / 2) := (by linarith : u < (u + v) / 2).trans_le
          (le_gapRight ht ((u + v) / 2))
        have hgl_mid : gapLeft t ((u + v) / 2) ≤ u := by
          obtain ⟨γ, hγ⟩ := ht.2.2.1 ((u + v) / 2)
          refine csSup_le ⟨t γ, ⟨γ, hγ.le, rfl⟩⟩ fun _ ⟨η, hη, hy⟩ ↦ hy ▸ ?_
          by_contra! huη; exact (by linarith : t η < v).not_ge (hnone η huη)
        obtain ⟨α, β, hadj, hgl', hgr'⟩ := exists_adjacent_gap_of_gapLeft_lt_gapRight ht
          (hgl_mid.trans_lt hlt_gr)
        have hβv : v ≤ t β := by
          by_contra! hβ_lt
          have h1 : u < t β := by linarith [hgr' ▸ le_gapRight ht ((u + v) / 2)]
          exact (hnone β h1).not_gt hβ_lt
        exact hno' ⟨α, β⟩ hadj ⟨hgl' ▸ hgl_mid, hβv⟩)
    · exact hnone δ hlt
  linarith

/-- Unique continuous extension of an order automorphism `σ : G ≃o G` across a tight embedding
`t : G → ℝ`, interpolating affinely on complementary gaps `(t α, t β)` and taking the lower-cut
supremum elsewhere. -/
noncomputable def extendTightFun {G : Type*} [LinearOrder G] (t : G → ℝ) (σ : G ≃o G)
    (x : ℝ) : ℝ :=
  have := Classical.propDecidable
  if hgap : ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < x ∧ x < t p.2 then
    t (σ hgap.choose.1) +
      ((x - t hgap.choose.1) / (t hgap.choose.2 - t hgap.choose.1)) *
        (t (σ hgap.choose.2) - t (σ hgap.choose.1))
  else sSup {y : ℝ | ∃ γ : G, t γ ≤ x ∧ y = t (σ γ)}

private lemma extendTightFun_pos {G : Type*} [LinearOrder G] (t : G → ℝ) (σ : G ≃o G) {x : ℝ}
    (hgap : ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < x ∧ x < t p.2) :
    extendTightFun t σ x =
      t (σ hgap.choose.1) +
        ((x - t hgap.choose.1) / (t hgap.choose.2 - t hgap.choose.1)) *
          (t (σ hgap.choose.2) - t (σ hgap.choose.1)) := by
  dsimp only [extendTightFun]
  exact @dite_eq_left _ (Classical.propDecidable _) hgap _ _ _

private lemma extendTightFun_neg {G : Type*} [LinearOrder G] (t : G → ℝ) (σ : G ≃o G) {x : ℝ}
    (hnogap : ¬ ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < x ∧ x < t p.2) :
    extendTightFun t σ x = sSup {y : ℝ | ∃ γ : G, t γ ≤ x ∧ y = t (σ γ)} := by
  dsimp only [extendTightFun]
  exact @dite_eq_right _ (Classical.propDecidable _) hnogap _ _ _

private lemma extendTightFun_eq_of_strict_gap {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) (σ : G ≃o G) {α β : G} (hadj : IsAdjacent α β) {x : ℝ}
    (hax : t α < x) (hxb : x < t β) :
    extendTightFun t σ x =
      t (σ α) + ((x - t α) / (t β - t α)) * (t (σ β) - t (σ α)) := by
  have hgap : ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < x ∧ x < t p.2 := ⟨⟨α, β⟩, hadj, hax, hxb⟩
  rw [extendTightFun_pos t σ hgap]
  obtain ⟨hadj', hax', hxb'⟩ := hgap.choose_spec
  obtain ⟨hl1, hr1⟩ := gapLeft_eq_of_strict_gap ht hadj hax hxb
  obtain ⟨hl2, hr2⟩ := gapLeft_eq_of_strict_gap ht hadj' hax' hxb'
  rw [ht.1.injective (hl2.symm.trans hl1), ht.1.injective (hr2.symm.trans hr1)]

private lemma extendTightFun_map_emb {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) (σ : G ≃o G) (γ : G) :
    extendTightFun t σ (t γ) = t (σ γ) := by
  have hnogap : ¬ ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < t γ ∧ t γ < t p.2 := by
    rintro ⟨⟨α, β⟩, hadj, ha, hb⟩
    exact hadj.2 γ ⟨ht.1.lt_iff_lt.mp ha, ht.1.lt_iff_lt.mp hb⟩
  rw [extendTightFun_neg t σ hnogap]
  have hbdd : BddAbove {y : ℝ | ∃ η : G, t η ≤ t γ ∧ y = t (σ η)} :=
    ⟨t (σ γ), fun _ ⟨_, hη, hy⟩ ↦ hy ▸ ht.1.monotone (σ.monotone (ht.1.le_iff_le.mp hη))⟩
  exact le_antisymm
    (csSup_le ⟨t (σ γ), ⟨γ, le_rfl, rfl⟩⟩ fun _ ⟨_, hη, hy⟩ ↦
      hy ▸ ht.1.monotone (σ.monotone (ht.1.le_iff_le.mp hη)))
    (le_csSup hbdd ⟨γ, le_rfl, rfl⟩)

private lemma extendTightFun_eq_of_adjacent {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) (σ : G ≃o G) {α β : G} (hadj : IsAdjacent α β) {x : ℝ}
    (hax : t α ≤ x) (hxb : x ≤ t β) :
    extendTightFun t σ x =
      t (σ α) + ((x - t α) / (t β - t α)) * (t (σ β) - t (σ α)) := by
  rcases eq_or_lt_of_le hax with rfl | hax_lt
  · rw [extendTightFun_map_emb ht σ α]; simp
  · rcases eq_or_lt_of_le hxb with rfl | hxb_lt
    · rw [extendTightFun_map_emb ht σ β, div_self (sub_ne_zero.mpr (ht.1 hadj.1).ne'), one_mul]
      ring
    · exact extendTightFun_eq_of_strict_gap ht σ hadj hax_lt hxb_lt

private lemma extendTightFun_gap_strictMono {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) (σ : G ≃o G) {α β : G} (hadj : IsAdjacent α β) {x y : ℝ}
    (hax : t α ≤ x) (hxy : x < y) (hyb : y ≤ t β) :
    extendTightFun t σ x < extendTightFun t σ y := by
  rw [extendTightFun_eq_of_adjacent ht σ hadj hax (hxy.le.trans hyb),
    extendTightFun_eq_of_adjacent ht σ hadj (hax.trans hxy.le) hyb]
  have hcoeff :=
    div_lt_div_of_pos_right (by linarith : x - t α < y - t α) (sub_pos.mpr (ht.1 hadj.1))
  have hσ : 0 < t (σ β) - t (σ α) := sub_pos.mpr (ht.1 (σ.strictMono hadj.1))
  linarith [mul_lt_mul_of_pos_right hcoeff hσ]

/-- `extendTightFun t σ` is strictly increasing. -/
theorem extendTightFun_strictMono {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) (σ : G ≃o G) : StrictMono (extendTightFun t σ) := by
  have hle_emb : ∀ u : ℝ, ∀ γ : G, u ≤ t γ → extendTightFun t σ u ≤ t (σ γ) := fun u γ hug ↦ by
    by_cases hgap : ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < u ∧ u < t p.2
    · obtain ⟨⟨α, β⟩, hadj, hau, hub⟩ := hgap
      have hα_lt : α < γ := ht.1.lt_iff_lt.mp (hau.trans_le hug)
      have hβ_le : β ≤ γ := not_lt.mp fun hlt ↦ hadj.2 γ ⟨hα_lt, hlt⟩
      have h1 := (extendTightFun_gap_strictMono ht σ hadj hau.le hub le_rfl).le
      rw [extendTightFun_map_emb ht σ β] at h1
      exact h1.trans (ht.1.monotone (σ.monotone hβ_le))
    · rw [extendTightFun_neg t σ hgap]
      obtain ⟨γ₀, hγ₀⟩ := ht.2.2.1 u
      exact csSup_le ⟨t (σ γ₀), ⟨γ₀, hγ₀.le, rfl⟩⟩ fun _ ⟨δ, hδu, hy⟩ ↦
        hy ▸ ht.1.monotone (σ.monotone (ht.1.le_iff_le.mp (hδu.trans hug)))
  have hemb_le : ∀ γ : G, ∀ v : ℝ, t γ ≤ v → t (σ γ) ≤ extendTightFun t σ v := fun γ v hgv ↦ by
    by_cases hgap : ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < v ∧ v < t p.2
    · obtain ⟨⟨α, β⟩, hadj, hav, hvb⟩ := hgap
      have hγ_lt : γ < β := ht.1.lt_iff_lt.mp (hgv.trans_lt hvb)
      have hγ_le : γ ≤ α := not_lt.mp fun hlt ↦ hadj.2 γ ⟨hlt, hγ_lt⟩
      have h1 := (extendTightFun_gap_strictMono ht σ hadj le_rfl hav hvb.le).le
      rw [extendTightFun_map_emb ht σ α] at h1
      exact (ht.1.monotone (σ.monotone hγ_le)).trans h1
    · rw [extendTightFun_neg t σ hgap]
      obtain ⟨δ₀, hδ₀⟩ := ht.2.1 v
      exact le_csSup ⟨t (σ δ₀), fun _ ⟨δ, hδv, hy⟩ ↦
        hy ▸ ht.1.monotone (σ.monotone (ht.1.le_iff_le.mp (hδv.trans hδ₀.le)))⟩ ⟨γ, hgv, rfl⟩
  have hlt_emb : ∀ u : ℝ, ∀ γ : G, u < t γ → extendTightFun t σ u < t (σ γ) := fun u γ hug ↦ by
    by_cases hgap : ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < u ∧ u < t p.2
    · obtain ⟨⟨α, β⟩, hadj, hau, hub⟩ := hgap
      have hα_lt : α < γ := ht.1.lt_iff_lt.mp (hau.trans hug)
      have hβ_le : β ≤ γ := not_lt.mp fun hlt ↦ hadj.2 γ ⟨hα_lt, hlt⟩
      have h1 := extendTightFun_gap_strictMono ht σ hadj hau.le hub le_rfl
      rw [extendTightFun_map_emb ht σ β] at h1
      exact h1.trans_le (ht.1.monotone (σ.monotone hβ_le))
    · by_cases hadj_cover : ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 ≤ u ∧ t γ ≤ t p.2
      · obtain ⟨⟨α, β⟩, hadj, hau, hγb⟩ := hadj_cover
        rcases eq_or_lt_of_le hau with rfl | hau_lt
        · rw [extendTightFun_map_emb ht σ α]
          exact ht.1 (σ.strictMono (ht.1.lt_iff_lt.mp hug))
        · exact absurd ⟨⟨α, β⟩, hadj, hau_lt, hug.trans_le hγb⟩ hgap
      · obtain ⟨η, huη, hηγ⟩ := exists_emb_btwn_of_no_strict_gap ht hug
          (fun p hp1 hp2 ↦ hgap ⟨p, hp1, hp2⟩) (fun p hp1 hp2 ↦ hadj_cover ⟨p, hp1, hp2⟩)
        exact (hle_emb u η huη.le).trans_lt (ht.1 (σ.strictMono (ht.1.lt_iff_lt.mp hηγ)))
  have hemb_lt : ∀ γ : G, ∀ v : ℝ, t γ < v → t (σ γ) < extendTightFun t σ v := fun γ v hgv ↦ by
    by_cases hgap : ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < v ∧ v < t p.2
    · obtain ⟨⟨α, β⟩, hadj, hav, hvb⟩ := hgap
      have hγ_lt : γ < β := ht.1.lt_iff_lt.mp (hgv.trans hvb)
      have hγ_le : γ ≤ α := not_lt.mp fun hlt ↦ hadj.2 γ ⟨hlt, hγ_lt⟩
      have h1 := extendTightFun_gap_strictMono ht σ hadj le_rfl hav hvb.le
      rw [extendTightFun_map_emb ht σ α] at h1
      exact (ht.1.monotone (σ.monotone hγ_le)).trans_lt h1
    · by_cases hadj_cover : ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 ≤ t γ ∧ v ≤ t p.2
      · obtain ⟨⟨α, β⟩, hadj, haγ, hvb⟩ := hadj_cover
        rcases eq_or_lt_of_le hvb with rfl | hvb_lt
        · rw [extendTightFun_map_emb ht σ β]
          exact ht.1 (σ.strictMono (ht.1.lt_iff_lt.mp hgv))
        · exact absurd ⟨⟨α, β⟩, hadj, haγ.trans_lt hgv, hvb_lt⟩ hgap
      · obtain ⟨η, hgη, hηv⟩ := exists_emb_btwn_of_no_strict_gap ht hgv
          (fun p hp1 ⟨ha, hb⟩ ↦ hp1.2 γ ⟨ht.1.lt_iff_lt.mp ha, ht.1.lt_iff_lt.mp hb⟩)
          (fun p hp1 hp2 ↦ hadj_cover ⟨p, hp1, hp2⟩)
        exact (ht.1 (σ.strictMono (ht.1.lt_iff_lt.mp hgη))).trans_le (hemb_le η v hηv.le)
  intro x y hxy
  by_cases hbetween : ∃ γ : G, x ≤ t γ ∧ t γ ≤ y
  · obtain ⟨γ, hxg, hgy⟩ := hbetween
    rcases eq_or_lt_of_le hxg with rfl | hxg_lt
    · exact (extendTightFun_map_emb ht σ γ).symm ▸ hemb_lt γ y hxy
    · exact (hlt_emb x γ hxg_lt).trans_le (hemb_le γ y hgy)
  · push Not at hbetween
    have hset : {z : ℝ | ∃ δ : G, y ≤ t δ ∧ z = t δ} = {z : ℝ | ∃ δ : G, x ≤ t δ ∧ z = t δ} := by
      ext z
      exact ⟨fun ⟨δ, hyδ, hz⟩ ↦ ⟨δ, (hxy.trans_le hyδ).le, hz⟩,
        fun ⟨δ, hxδ, hz⟩ ↦ ⟨δ, not_lt.mp fun hδy ↦ (hbetween δ hxδ).not_gt hδy, hz⟩⟩
    have hgap_lt : gapLeft t x < gapRight t x :=
      ((gapLeft_le ht x).trans_lt hxy).trans_le
        ((le_gapRight ht y).trans_eq (by simp only [gapRight, hset]))
    obtain ⟨α, β, hadj, hgl, hgr⟩ := exists_adjacent_gap_of_gapLeft_lt_gapRight ht hgap_lt
    have hgr_y : gapRight t y = t β := by simpa only [gapRight, hset] using hgr
    exact extendTightFun_gap_strictMono ht σ hadj (hgl ▸ gapLeft_le ht x) hxy
      (hgr_y ▸ le_gapRight ht y)

private lemma extendTightFun_id {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) (x : ℝ) : extendTightFun t (OrderIso.refl G) x = x := by
  by_cases hgap : ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < x ∧ x < t p.2
  · obtain ⟨⟨α, β⟩, hadj, hax, hxb⟩ := hgap
    rw [extendTightFun_eq_of_strict_gap ht (OrderIso.refl G) hadj hax hxb]
    simp only [OrderIso.refl_apply, div_mul_cancel₀ _ (sub_ne_zero.mpr (ht.1 hadj.1).ne')]; ring
  · rw [extendTightFun_neg t (OrderIso.refl G) hgap]
    exact (gapLeft_eq_self_of_no_strict_gap ht hgap).1

private lemma extendTightFun_comp {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) (σ₁ σ₂ : G ≃o G) (x : ℝ) :
    extendTightFun t σ₁ (extendTightFun t σ₂ x) = extendTightFun t (σ₂.trans σ₁) x := by
  by_cases hgap : ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < x ∧ x < t p.2
  · obtain ⟨⟨α, β⟩, hadj, hax, hxb⟩ := hgap
    have hadj' : IsAdjacent (σ₂ α) (σ₂ β) :=
      ⟨σ₂.strictMono hadj.1, fun γ ⟨h1, h2⟩ ↦
        hadj.2 (σ₂.symm γ) ⟨by simpa using σ₂.symm.strictMono h1,
          by simpa using σ₂.symm.strictMono h2⟩⟩
    have hax' : t (σ₂ α) < extendTightFun t σ₂ x := by
      have h := extendTightFun_strictMono ht σ₂ hax
      rwa [extendTightFun_map_emb ht σ₂ α] at h
    have hxb' : extendTightFun t σ₂ x < t (σ₂ β) := by
      have h := extendTightFun_strictMono ht σ₂ hxb
      rwa [extendTightFun_map_emb ht σ₂ β] at h
    rw [extendTightFun_eq_of_strict_gap ht σ₁ hadj' hax' hxb',
      extendTightFun_eq_of_strict_gap ht σ₂ hadj hax hxb,
      extendTightFun_eq_of_strict_gap ht (σ₂.trans σ₁) hadj hax hxb]
    have h1 : t β - t α ≠ 0 := sub_ne_zero.mpr (ht.1 hadj.1).ne'
    have h2 : t (σ₂ β) - t (σ₂ α) ≠ 0 := sub_ne_zero.mpr (ht.1 hadj'.1).ne'
    simp only [OrderIso.trans_apply]; field_simp; ring
  · set y := extendTightFun t σ₂ x
    have hgap' : ¬ ∃ q : G × G, IsAdjacent q.1 q.2 ∧ t q.1 < y ∧ y < t q.2 := by
      rintro ⟨⟨α', β'⟩, hadj', hay, hyb⟩
      set α := σ₂.symm α'; set β := σ₂.symm β'
      have hadj : IsAdjacent α β :=
        ⟨σ₂.symm.strictMono hadj'.1, fun γ ⟨h1, h2⟩ ↦
          hadj'.2 (σ₂ γ) ⟨by simpa [α] using σ₂.strictMono h1,
            by simpa [β] using σ₂.strictMono h2⟩⟩
      have hax : t α < x := by
        rw [← (extendTightFun_strictMono ht σ₂).lt_iff_lt, extendTightFun_map_emb ht σ₂ α]
        simpa [α] using hay
      have hxb : x < t β := by
        rw [← (extendTightFun_strictMono ht σ₂).lt_iff_lt, extendTightFun_map_emb ht σ₂ β]
        simpa [β] using hyb
      exact hgap ⟨⟨α, β⟩, hadj, hax, hxb⟩
    rw [extendTightFun_neg t σ₁ hgap', extendTightFun_neg t (σ₂.trans σ₁) hgap]
    congr 1; ext z
    exact ⟨fun ⟨δ, hdy, hz⟩ ↦ ⟨σ₂.symm δ, by
        rw [← (extendTightFun_strictMono ht σ₂).le_iff_le, extendTightFun_map_emb ht σ₂]
        simpa using hdy, by simp [hz]⟩,
      fun ⟨γ, hgx, hz⟩ ↦ ⟨σ₂ γ, by
        have h := (extendTightFun_strictMono ht σ₂).monotone hgx
        rwa [extendTightFun_map_emb ht σ₂ γ] at h, hz⟩⟩

/-- Order-automorphism extension of `σ : G ≃o G` across a tight embedding `t : G → ℝ`. -/
noncomputable def extendTightOrderIso {G : Type*} [LinearOrder G] {t : G → ℝ}
    (ht : IsTightEmbedding t) (σ : G ≃o G) : ℝ ≃o ℝ where
  toFun := extendTightFun t σ
  invFun := extendTightFun t σ.symm
  left_inv x := by rw [extendTightFun_comp ht, OrderIso.self_trans_symm, extendTightFun_id ht]
  right_inv x := by rw [extendTightFun_comp ht, OrderIso.symm_trans_self, extendTightFun_id ht]
  map_rel_iff' {_ _} := (extendTightFun_strictMono ht σ).le_iff_le

/-- **Linear Dynamic Realisation of a Tight Embedding**: for any tight embedding `t : G → ℝ`, left
multiplication extends uniquely across complementary gaps to a group homomorphism
`linearDynamicRealisationOfTight ht : G →* (ℝ ≃o ℝ)`. -/
noncomputable def linearDynamicRealisationOfTight {G : Type*} [Group G] [LinearOrder G]
    [MulLeftMono G] {t : G → ℝ} (ht : IsTightEmbedding t) : G →* (ℝ ≃o ℝ) where
  toFun g := extendTightOrderIso ht (OrderIso.mulLeft g)
  map_one' := by
    ext x
    change extendTightFun t (OrderIso.mulLeft (1 : G)) x = x
    rw [show OrderIso.mulLeft (1 : G) = OrderIso.refl G by ext y; simp, extendTightFun_id ht]
  map_mul' g h := by
    ext x; rw [RelIso.mul_apply]
    change extendTightFun t (OrderIso.mulLeft (g * h)) x =
      extendTightFun t (OrderIso.mulLeft g) (extendTightFun t (OrderIso.mulLeft h) x)
    rw [extendTightFun_comp ht, show (OrderIso.mulLeft h).trans (OrderIso.mulLeft g) =
      OrderIso.mulLeft (g * h) by ext y; simp [mul_assoc]]

/-- Action on the embedded orbit: `linearDynamicRealisationOfTight ht g (t γ) = t (g * γ)`. -/
theorem linearDynamicRealisationOfTight_apply_emb {G : Type*} [Group G]
    [LinearOrder G] [MulLeftMono G] {t : G → ℝ} (ht : IsTightEmbedding t) (g γ : G) :
    linearDynamicRealisationOfTight ht g (t γ) = t (g * γ) :=
  extendTightFun_map_emb ht (OrderIso.mulLeft g) γ

/-- Faithfulness of `Group.linearDynamicRealisationOfTight`. -/
theorem linearDynamicRealisationOfTight_injective {G : Type*} [Group G] [LinearOrder G]
    [MulLeftMono G] {t : G → ℝ} (ht : IsTightEmbedding t) :
    Function.Injective (linearDynamicRealisationOfTight ht) := by
  intro g h hgh
  have heq := DFunLike.congr_fun hgh (t 1)
  rw [linearDynamicRealisationOfTight_apply_emb, linearDynamicRealisationOfTight_apply_emb,
    mul_one, mul_one] at heq
  exact ht.1.injective heq

/-- Absence of global fixed points for `Group.linearDynamicRealisationOfTight`. -/
theorem linearDynamicRealisationOfTight_no_global_fixed_points {G : Type*} [Group G]
    [LinearOrder G] [MulLeftMono G] {t : G → ℝ} (ht : IsTightEmbedding t) (x : ℝ) :
    ∃ g : G, linearDynamicRealisationOfTight ht g x ≠ x := by
  rcases le_or_gt (t 1) x with h1x | hx1
  · obtain ⟨g, hxg⟩ := ht.2.1 x
    refine ⟨g, fun hfix ↦ hxg.not_ge ?_⟩
    have h := (linearDynamicRealisationOfTight ht g).monotone h1x
    rwa [linearDynamicRealisationOfTight_apply_emb, mul_one, hfix] at h
  · obtain ⟨g, hgx⟩ := ht.2.2.1 x
    refine ⟨g, fun hfix ↦ hgx.not_ge ?_⟩
    have h := (linearDynamicRealisationOfTight ht g).monotone hx1.le
    rwa [linearDynamicRealisationOfTight_apply_emb, mul_one, hfix] at h

private lemma linearDynamicRealisationOfTight_tightEmbedding_centralGen {G : Type*} [Group G]
    [Countable G] [LinearOrder G] [MulLeftMono G] (z : G) (hz1 : 1 < z) (hzc : IsCofinal z)
    (x : ℝ) :
    linearDynamicRealisationOfTight (isTightEmbedding_tightEmbedding z hz1 hzc) z x = x + 1 := by
  set t := tightEmbedding z hz1 hzc
  set ht := isTightEmbedding_tightEmbedding z hz1 hzc
  have hshift : ∀ γ : G, t (z * γ) = t γ + 1 := fun γ ↦ by
    simpa [zpow_one, add_comm] using tightEmbedding_zpow_mul z hz1 hzc 1 γ
  change extendTightFun t (OrderIso.mulLeft z) x = x + 1
  by_cases hgap : ∃ p : G × G, IsAdjacent p.1 p.2 ∧ t p.1 < x ∧ x < t p.2
  · obtain ⟨⟨α, β⟩, hadj, hax, hxb⟩ := hgap
    rw [extendTightFun_eq_of_strict_gap ht (OrderIso.mulLeft z) hadj hax hxb]
    change t (z * α) + ((x - t α) / (t β - t α)) * (t (z * β) - t (z * α)) = x + 1
    rw [hshift α, hshift β]
    have hne : t β - t α ≠ 0 := sub_ne_zero.mpr (ht.1 hadj.1).ne'
    field_simp; ring
  · rw [extendTightFun_neg t (OrderIso.mulLeft z) hgap]
    have heq : gapLeft t x = x := (gapLeft_eq_self_of_no_strict_gap ht hgap).1
    obtain ⟨γ₀, hγ₀⟩ := ht.2.2.1 x
    have hbdd1 : BddAbove {y : ℝ | ∃ γ : G, t γ ≤ x ∧ y = t γ} := ⟨x, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩
    have hbdd2 : BddAbove {y : ℝ | ∃ γ : G, t γ ≤ x ∧ y = t (OrderIso.mulLeft z γ)} :=
      ⟨x + 1, fun _ ⟨γ, h, hy⟩ ↦ by rw [hy]; simp only [OrderIso.mulLeft_apply, hshift]; linarith⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨t (OrderIso.mulLeft z γ₀), ⟨γ₀, hγ₀.le, rfl⟩⟩ fun _ ⟨γ, hgx, hy⟩ ↦ ?_
      rw [hy]; simp only [OrderIso.mulLeft_apply, hshift]
      linarith [heq ▸ le_csSup hbdd1 ⟨γ, hgx, rfl⟩]
    · have hle : gapLeft t x ≤
          sSup {y : ℝ | ∃ γ : G, t γ ≤ x ∧ y = t (OrderIso.mulLeft z γ)} - 1 := by
        refine csSup_le ⟨t γ₀, ⟨γ₀, hγ₀.le, rfl⟩⟩ fun _ ⟨γ, hgx, hy⟩ ↦ ?_
        have h1 : t (OrderIso.mulLeft z γ) ≤
            sSup {y : ℝ | ∃ γ : G, t γ ≤ x ∧ y = t (OrderIso.mulLeft z γ)} :=
          le_csSup hbdd2 ⟨γ, hgx, rfl⟩
        have h2 : t (OrderIso.mulLeft z γ) = t γ + 1 := by
          simp only [OrderIso.mulLeft_apply, hshift]
        linarith
      linarith [heq ▸ hle]

/-- **Lifted Dynamic Realisation**: for any countable left-ordered group `(G, <)` with a central
positive cofinal element `z`, `Group.liftDynamicRealisation z hz hz1 hzc` is an injective
homomorphism `G →* Units CircleDeg1Lift` sending `z` to unit translation. -/
noncomputable def liftDynamicRealisation {G : Type*} [Group G] [Countable G] [LinearOrder G]
    [MulLeftMono G] (z : G) (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) : G →* Units CircleDeg1Lift where
  toFun g :=
    OrderIso.unitCircleDeg1LiftOfOrderIso
      (linearDynamicRealisationOfTight (isTightEmbedding_tightEmbedding z hz1 hzc) g)
      fun x ↦ by
        set ρ₀ := linearDynamicRealisationOfTight (isTightEmbedding_tightEmbedding z hz1 hzc)
        calc ρ₀ g (x + 1)
            = ρ₀ g (ρ₀ z x) := by
                rw [linearDynamicRealisationOfTight_tightEmbedding_centralGen z hz1 hzc]
          _ = ρ₀ (g * z) x := by rw [map_mul, RelIso.mul_apply]
          _ = ρ₀ (z * g) x := by rw [(Subgroup.mem_center_iff.mp hz g).symm]
          _ = ρ₀ z (ρ₀ g x) := by rw [map_mul, RelIso.mul_apply]
          _ = ρ₀ g x + 1 :=
              linearDynamicRealisationOfTight_tightEmbedding_centralGen z hz1 hzc (ρ₀ g x)
  map_one' := by apply Units.ext; ext x; simp
  map_mul' g h := by apply Units.ext; ext x; simp [CircleDeg1Lift.coe_mul, RelIso.mul_apply]

/-- Evaluation of `Group.liftDynamicRealisation` on the normalized tight orbit. -/
theorem liftDynamicRealisation_apply_tightEmbedding {G : Type*} [Group G]
    [Countable G] [LinearOrder G] [MulLeftMono G] (z : G) (hz : z ∈ Subgroup.center G)
    (hz1 : 1 < z) (hzc : IsCofinal z) (g γ : G) :
    ((liftDynamicRealisation z hz hz1 hzc g : CircleDeg1Lift) : ℝ → ℝ)
        (tightEmbedding z hz1 hzc γ) =
      tightEmbedding z hz1 hzc (g * γ) :=
  linearDynamicRealisationOfTight_apply_emb (isTightEmbedding_tightEmbedding z hz1 hzc) g γ

/-- Evaluation of `Group.liftDynamicRealisation` at `0`:
`liftDynamicRealisation z hz hz1 hzc g 0 = tightEmbedding z hz1 hzc g`. -/
@[simp, grind =] theorem liftDynamicRealisation_apply_zero {G : Type*} [Group G] [Countable G]
    [LinearOrder G] [MulLeftMono G] (z : G) (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) (g : G) :
    ((liftDynamicRealisation z hz hz1 hzc g : CircleDeg1Lift) : ℝ → ℝ) 0 =
      tightEmbedding z hz1 hzc g := by
  simpa [tightEmbedding_one, mul_one] using
    liftDynamicRealisation_apply_tightEmbedding z hz hz1 hzc g 1

/-- `Group.liftDynamicRealisation` sends the central generator `z` to unit translation. -/
@[simp, grind =] theorem liftDynamicRealisation_centralGen {G : Type*} [Group G] [Countable G]
    [LinearOrder G] [MulLeftMono G] (z : G) (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) :
    liftDynamicRealisation z hz hz1 hzc z =
      CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1) := by
  apply Units.ext; ext x
  rw [CircleDeg1Lift.intShiftHom_apply]
  change linearDynamicRealisationOfTight (isTightEmbedding_tightEmbedding z hz1 hzc) z x =
    (1 : ℤ) + x
  rw [linearDynamicRealisationOfTight_tightEmbedding_centralGen z hz1 hzc]; ring

/-- Injectivity of `Group.liftDynamicRealisation`. -/
theorem liftDynamicRealisation_injective {G : Type*} [Group G] [Countable G] [LinearOrder G]
    [MulLeftMono G] (z : G) (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) : Function.Injective (liftDynamicRealisation z hz hz1 hzc) := by
  intro g h hgh
  have heq := congrArg (fun u : Units CircleDeg1Lift ↦ ((u : CircleDeg1Lift) : ℝ → ℝ) 0) hgh
  rw [liftDynamicRealisation_apply_zero, liftDynamicRealisation_apply_zero] at heq
  exact (isTightEmbedding_tightEmbedding z hz1 hzc).1.injective heq

/-- **Translation Number Preservation**: for every `g : G`, the dynamical translation number of
`Group.liftDynamicRealisation z hz hz1 hzc g` equals `Group.algTranslationNumber z g`. -/
theorem unitTranslationNumber_liftDynamicRealisation {G : Type*} [Group G] [Countable G]
    [LinearOrder G] [MulLeftMono G] (z : G) (hz : z ∈ Subgroup.center G) (hz1 : 1 < z)
    (hzc : IsCofinal z) (g : G) :
    CircleDeg1Lift.unitTranslationNumber (liftDynamicRealisation z hz hz1 hzc g) =
      algTranslationNumber z g := by
  set ρ := liftDynamicRealisation z hz hz1 hzc
  have h1 := algTranslationNumber_tendsto hz hz1 hzc g
  have h2 : Tendsto (fun n : ℕ ↦ ((ρ (g ^ n) : CircleDeg1Lift) 0) / (n : ℝ)) atTop
      (𝓝 (CircleDeg1Lift.unitTranslationNumber (ρ g))) := by
    simpa only [map_pow, Units.val_pow_eq_pow_val, CircleDeg1Lift.unitTranslationNumber_apply] using
      (ρ g : CircleDeg1Lift).tendsto_translation_number₀
  have hbound : ∀ x : G, |tightEmbedding z hz1 hzc x - (cofinalFloor z x : ℝ)| ≤ 1 := fun x ↦ by
    have hlow : (cofinalFloor z x : ℝ) ≤ tightEmbedding z hz1 hzc x := by
      have h := (isTightEmbedding_tightEmbedding z hz1 hzc).1.monotone
        (zpow_cofinalFloor_le hz1 hzc x)
      rwa [tightEmbedding_zpow] at h
    have hhigh : tightEmbedding z hz1 hzc x < (cofinalFloor z x : ℝ) + 1 := by
      have h := (isTightEmbedding_tightEmbedding z hz1 hzc).1
        (lt_zpow_cofinalFloor_add_one hz1 hzc x)
      rw [tightEmbedding_zpow] at h; exact_mod_cast h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : Tendsto (fun n : ℕ ↦ ((ρ (g ^ n) : CircleDeg1Lift) 0) / (n : ℝ) -
      (cofinalFloor z (g ^ n) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [liftDynamicRealisation_apply_zero, Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (hbound (g ^ n)) hn_pos.le
  linarith [tendsto_nhds_unique (h2.sub h1) hdiff]

end TightEmbeddingAndDynamicRealisation

end Group

/-! ### Dynamic realisation of countable circularly ordered groups on `UnitAddCircle` -/

namespace Order.Circular

/-- Countability of the central extension `CircularExtension f` whenever `G` is countable. -/
instance instCountableCircularExtension {G : Type*} (f : G → G → ℤ) [Countable G] :
    Countable (CircularExtension f) :=
  Function.Injective.countable (f := fun x : CircularExtension f ↦ (x.z, x.g))
    fun _ _ h ↦ CircularExtension.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

section CircleDynamicRealisation

variable {G : Type*} [Group G]

/-- Lifted dynamic realisation of a countable circularly ordered group `(G, f)` into
`Units CircleDeg1Lift`, obtained by restricting the lifted dynamic realisation of
`CircularExtension f` to the zero section `g ↦ ⟨0, g⟩`. -/
noncomputable def circleDynamicRealisationLift (f : G → G → ℤ) [hf : IsInhomCircularOrder f]
    [Countable G] (g : G) : Units CircleDeg1Lift :=
  Group.liftDynamicRealisation (CircularExtension.centralGen f)
    CircularExtension.centralGen_mem_center CircularExtension.one_lt_centralGen
    CircularExtension.isCofinal_centralGen ⟨0, g⟩

/-- Cocycle multiplicativity of `Order.Circular.circleDynamicRealisationLift`. -/
theorem circleDynamicRealisationLift_mul (f : G → G → ℤ) [hf : IsInhomCircularOrder f]
    [Countable G] (g h : G) :
    circleDynamicRealisationLift f g * circleDynamicRealisationLift f h =
      CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd (f g h)) *
        circleDynamicRealisationLift f (g * h) := by
  dsimp only [circleDynamicRealisationLift]
  rw [← map_mul]
  have heq : (⟨0, g⟩ : CircularExtension f) * ⟨0, h⟩ =
      (CircularExtension.centralGen f) ^ (f g h) * ⟨0, g * h⟩ := by
    rw [CircularExtension.centralGen_zpow]; ext <;> simp [hf.one_left]
  rw [heq, map_mul, map_zpow, Group.liftDynamicRealisation_centralGen]
  have h1 : CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd (1 : ℤ)) ^ f g h =
      CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd (f g h)) := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [h1]

/-- **Circle Dynamic Realisation**: canonical faithful homomorphism from a countable circularly
ordered group `(G, f)` to the orientation-preserving circle homeomorphism group
`UnitAddCircle ≃ₜ UnitAddCircle`. -/
noncomputable def circleDynamicRealisation (f : G → G → ℤ) [hf : IsInhomCircularOrder f]
    [Countable G] : G →* (UnitAddCircle ≃ₜ UnitAddCircle) where
  toFun g := CircleDeg1Lift.toUnitAddCircleHomeo (circleDynamicRealisationLift f g)
  map_one' := by
    have hone : circleDynamicRealisationLift f (1 : G) = 1 :=
      map_one (Group.liftDynamicRealisation (CircularExtension.centralGen f)
        CircularExtension.centralGen_mem_center CircularExtension.one_lt_centralGen
        CircularExtension.isCofinal_centralGen)
    change CircleDeg1Lift.toUnitAddCircleHomeo (circleDynamicRealisationLift f 1) = 1
    rw [hone, map_one]
  map_mul' g h := by
    rw [← map_mul, circleDynamicRealisationLift_mul f g h, map_mul]
    have hker : CircleDeg1Lift.toUnitAddCircleHomeo
        (CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd (f g h))) = 1 := by
      rw [← MonoidHom.mem_ker, CircleDeg1Lift.ker_toUnitAddCircleHomeo_eq_range_intShiftHom]
      exact ⟨Multiplicative.ofAdd (f g h), rfl⟩
    rw [hker, one_mul]

/-- Faithfulness of `Order.Circular.circleDynamicRealisation`. -/
theorem circleDynamicRealisation_injective (f : G → G → ℤ) [hf : IsInhomCircularOrder f]
    [Countable G] : Function.Injective (circleDynamicRealisation f) := by
  intro g h hgh
  have h1 : circleDynamicRealisation f (g⁻¹ * h) = 1 := by
    rw [map_mul, map_inv, hgh, inv_mul_cancel]
  change CircleDeg1Lift.toUnitAddCircleHomeo (circleDynamicRealisationLift f (g⁻¹ * h)) = 1 at h1
  rw [← MonoidHom.mem_ker, CircleDeg1Lift.ker_toUnitAddCircleHomeo_eq_range_intShiftHom] at h1
  obtain ⟨k, hk⟩ := h1
  have h1' : CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd (1 : ℤ)) ^
      (Multiplicative.toAdd k) = CircleDeg1Lift.intShiftHom k := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  have hlift : Group.liftDynamicRealisation (CircularExtension.centralGen f)
      CircularExtension.centralGen_mem_center CircularExtension.one_lt_centralGen
      CircularExtension.isCofinal_centralGen ⟨0, g⁻¹ * h⟩ =
      Group.liftDynamicRealisation (CircularExtension.centralGen f)
        CircularExtension.centralGen_mem_center CircularExtension.one_lt_centralGen
        CircularExtension.isCofinal_centralGen
        ((CircularExtension.centralGen f) ^ (Multiplicative.toAdd k)) := by
    rw [map_zpow, Group.liftDynamicRealisation_centralGen, h1']
    exact hk.symm
  have hinj := Group.liftDynamicRealisation_injective (CircularExtension.centralGen f)
    CircularExtension.centralGen_mem_center CircularExtension.one_lt_centralGen
    CircularExtension.isCofinal_centralGen hlift
  have hg : (⟨0, g⁻¹ * h⟩ : CircularExtension f).g =
      ((CircularExtension.centralGen f) ^ (Multiplicative.toAdd k)).g := congrArg _ hinj
  rw [CircularExtension.centralGen_zpow] at hg
  exact inv_mul_eq_one.mp hg

/-- Every homeomorphism in the image of `circleDynamicRealisation` is orientation-preserving. -/
theorem isOrientationPreservingCircleHomeo_circleDynamicRealisation (f : G → G → ℤ)
    [hf : IsInhomCircularOrder f] [Countable G] (g : G) :
    Dynamics.IsOrientationPreservingCircleHomeo (circleDynamicRealisation f g) :=
  CircleDeg1Lift.isOrientationPreservingCircleHomeo_toUnitAddCircleHomeo
    (circleDynamicRealisationLift f g)

/-- **Poincaré Rotation Number vs Algebraic Rotation Number**: for every `g : G`, the dynamical
circle rotation number of `circleDynamicRealisation f g` equals `algRotationNumber f g`. -/
theorem circleRotationNumber_circleDynamicRealisation (f : G → G → ℤ) [hf : IsInhomCircularOrder f]
    [Countable G] (g : G) :
    Dynamics.circleRotationNumber (circleDynamicRealisation f g) = algRotationNumber f g := by
  change Dynamics.circleRotationNumber
      (CircleDeg1Lift.toUnitAddCircleHomeo (circleDynamicRealisationLift f g)) =
    Int.fract (Group.algTranslationNumber (CircularExtension.centralGen f) ⟨0, g⟩)
  rw [CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo]
  exact congrArg Int.fract (Group.unitTranslationNumber_liftDynamicRealisation
    (CircularExtension.centralGen f) CircularExtension.centralGen_mem_center
    CircularExtension.one_lt_centralGen CircularExtension.isCofinal_centralGen ⟨0, g⟩)

end CircleDynamicRealisation

section ExamplesAndWitnesses

/-- Concrete witness under standard Lean axioms: on the two-element group `ℤˣ`, the algebraic
rotation number of the
generator `-1` is `1 / 2`. -/
theorem algRotationNumber_unitsInt_neg_one :
    algRotationNumber unitsIntCircularOrder (-1 : ℤˣ) = 1 / 2 := by
  set z := CircularExtension.centralGen unitsIntCircularOrder
  have hz := CircularExtension.centralGen_mem_center (f := unitsIntCircularOrder)
  have hz1 := CircularExtension.one_lt_centralGen (f := unitsIntCircularOrder)
  have hzc := CircularExtension.isCofinal_centralGen (f := unitsIntCircularOrder)
  have hsq : (⟨0, (-1 : ℤˣ)⟩ : CircularExtension unitsIntCircularOrder) ^ 2 = z ^ (1 : ℤ) := by
    rw [sq, CircularExtension.centralGen_zpow]; ext
    · simp [unitsIntCircularOrder_def]
    · decide
  have hτ : Group.algTranslationNumber z
      (⟨0, (-1 : ℤˣ)⟩ : CircularExtension unitsIntCircularOrder) = 1 / 2 := by
    have h := Group.algTranslationNumber_pow hz hz1 hzc
      (⟨0, (-1 : ℤˣ)⟩ : CircularExtension unitsIntCircularOrder) 2
    have h1 := Group.algTranslationNumber_zpow hz hz1 hzc 1
    change Group.algTranslationNumber z
        ((⟨0, (-1 : ℤˣ)⟩ : CircularExtension unitsIntCircularOrder) ^ 2) =
      (2 : ℝ) * Group.algTranslationNumber z ⟨0, (-1 : ℤˣ)⟩ at h
    rw [hsq, h1, Int.cast_one] at h; linarith
  rw [algRotationNumber_def, hτ]; norm_num

/-- Concrete witness under standard Lean axioms: the circle dynamic realisation of `ℤˣ` realizes
`-1` as an
orientation-preserving circle homeomorphism of rotation number `1 / 2`. -/
theorem circleRotationNumber_unitsInt_neg_one :
    Dynamics.circleRotationNumber (circleDynamicRealisation unitsIntCircularOrder (-1 : ℤˣ)) =
      1 / 2 := by
  rw [circleRotationNumber_circleDynamicRealisation, algRotationNumber_unitsInt_neg_one]

end ExamplesAndWitnesses

end Order.Circular
