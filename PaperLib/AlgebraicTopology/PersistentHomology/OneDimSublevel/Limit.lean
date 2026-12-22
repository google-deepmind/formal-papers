module

public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.Diagram
public import Mathlib.Topology.Sequences

/-!
# Bottleneck Cauchy Completeness of Persistence Diagrams

This module establishes the bottleneck Cauchy completeness theorem
(`AlgebraicTopology.exists_limit_of_cauchy`): every sequence of planar persistence diagrams
$(D_k)_{k \in \mathbb{N}}$ satisfying `IsBottleneckMatched (D k) (D m) (δ k)` for all $k \le m$
with $\delta_k \ge 0$ and $\delta_k \to 0$ converges in bottleneck distance to a limiting
persistence diagram $D_\infty$.

## Main declarations

- `AlgebraicTopology.exists_limit_of_cauchy`: existence of a limiting persistence diagram for any
  bottleneck-Cauchy sequence.

## References

* Thomas Bonis, Frédéric Chazal, Bertrand Michel, Wojciech Reise, *Topological phase estimation
  method for reparameterized periodic functions*, arXiv:2205.14390 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace AlgebraicTopology

@[instance_reducible]
private def sigmaFintype {α : Type*} {β : α → Type*} (hα : Fintype α)
    (hβ : ∀ a, Fintype (β a)) : Fintype (Σ a, β a) :=
  @Sigma.instFintype α β hβ hα

private noncomputable def ballCount (D : LocallyFiniteDiagram) (x : ℝ × ℝ) (ρ : ℝ) : ℕ :=
  if h : 2 * ρ < x.2 - x.1 then
    let hfin : {q ∈ D.supp | dist q x < ρ}.Finite :=
      (D.finite_supp_pers_gt (x.2 - x.1 - 2 * ρ) (by linarith)).subset fun q ⟨hq, hd⟩ ↦ by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
        have h1 : |q.1 - x.1| < ρ := lt_of_le_of_lt (le_max_left _ _) hd
        have h2 : |q.2 - x.2| < ρ := lt_of_le_of_lt (le_max_right _ _) hd
        rw [abs_lt] at h1 h2
        exact ⟨hq, by linarith⟩
    ∑ q ∈ hfin.toFinset, D.mult q
  else 0

private lemma ballCount_eq_card_slots (D : LocallyFiniteDiagram) (x : ℝ × ℝ) (ρ : ℝ)
    (h : 2 * ρ < x.2 - x.1) :
    ballCount D x ρ = Nat.card {s : D.Slot // dist (D.point s) x < ρ} := by
  rw [ballCount, dite_eq_left h]
  set hfin : {q ∈ D.supp | dist q x < ρ}.Finite :=
    (D.finite_supp_pers_gt (x.2 - x.1 - 2 * ρ) (by linarith)).subset fun q ⟨hq, hd⟩ ↦ by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
      have h1 : |q.1 - x.1| < ρ := lt_of_le_of_lt (le_max_left _ _) hd
      have h2 : |q.2 - x.2| < ρ := lt_of_le_of_lt (le_max_right _ _) hd
      rw [abs_lt] at h1 h2
      exact ⟨hq, by linarith⟩
  let e : {s : D.Slot // dist (D.point s) x < ρ} ≃ Σ q : hfin.toFinset, Fin (D.mult q.val) :=
    { toFun := fun s ↦ ⟨⟨s.val.1, hfin.mem_toFinset.mpr ⟨Fin.pos s.val.2, s.property⟩⟩, s.val.2⟩
      invFun := fun u ↦ ⟨⟨u.1.val, u.2⟩, (hfin.mem_toFinset.mp u.1.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Finset.sum_attach]

private lemma ballCount_le_of_isBottleneckMatched {D₁ D₂ : LocallyFiniteDiagram} {δ : ℝ}
    (hm : IsBottleneckMatched D₁ D₂ δ) {x : ℝ × ℝ} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ + δ < ρ₂) (hρ₂ : 2 * ρ₂ < x.2 - x.1) :
    ballCount D₁ x ρ₁ ≤ ballCount D₂ x ρ₂ := by
  classical
  have h1 : 2 * ρ₁ < x.2 - x.1 := by linarith [hm.1]
  rw [ballCount_eq_card_slots D₁ x ρ₁ h1, ballCount_eq_card_slots D₂ x ρ₂ hρ₂]
  rcases hm with ⟨hδ, m, hpair, hleft, _⟩
  let A := {s : D₁.Slot // dist (D₁.point s) x < ρ₁}
  let B := {t : D₂.Slot // dist (D₂.point t) x < ρ₂}
  have hfinA : {q ∈ D₁.supp | dist q x < ρ₁}.Finite :=
    (D₁.finite_supp_pers_gt (x.2 - x.1 - 2 * ρ₁) (by linarith)).subset fun q ⟨hq, hd⟩ ↦ by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
      have ha : |q.1 - x.1| < ρ₁ := lt_of_le_of_lt (le_max_left _ _) hd
      have hb : |q.2 - x.2| < ρ₁ := lt_of_le_of_lt (le_max_right _ _) hd
      rw [abs_lt] at ha hb
      exact ⟨hq, by linarith⟩
  have hfinB : {q ∈ D₂.supp | dist q x < ρ₂}.Finite :=
    (D₂.finite_supp_pers_gt (x.2 - x.1 - 2 * ρ₂) (by linarith)).subset fun q ⟨hq, hd⟩ ↦ by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
      have ha : |q.1 - x.1| < ρ₂ := lt_of_le_of_lt (le_max_left _ _) hd
      have hb : |q.2 - x.2| < ρ₂ := lt_of_le_of_lt (le_max_right _ _) hd
      rw [abs_lt] at ha hb
      exact ⟨hq, by linarith⟩
  let eA : A ≃ Σ q : hfinA.toFinset, Fin (D₁.mult q.val) :=
    { toFun := fun s ↦ ⟨⟨s.val.1, hfinA.mem_toFinset.mpr ⟨Fin.pos s.val.2, s.property⟩⟩, s.val.2⟩
      invFun := fun u ↦ ⟨⟨u.1.val, u.2⟩, (hfinA.mem_toFinset.mp u.1.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eB : B ≃ Σ q : hfinB.toFinset, Fin (D₂.mult q.val) :=
    { toFun := fun t ↦ ⟨⟨t.val.1, hfinB.mem_toFinset.mpr ⟨Fin.pos t.val.2, t.property⟩⟩, t.val.2⟩
      invFun := fun u ↦ ⟨⟨u.1.val, u.2⟩, (hfinB.mem_toFinset.mp u.1.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let instFA : Fintype A := Fintype.ofEquiv _ eA.symm
  let instFB : Fintype B := Fintype.ofEquiv _ eB.symm
  have hfwd : ∀ s : A, ∃ t : B, m s.val = some t.val := by
    intro s
    rcases hms : m s.val with _ | t
    · have hd := hleft s.val hms
      have htri := dist_triangle x (D₁.point s.val) (diagonalProj (D₁.point s.val))
      have hproj := dist_diagonalProj_le_of_mem_diagonal x
        (diagonalProj_mem_diagonal (D₁.point s.val))
      rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr (by linarith))] at hproj
      rw [dist_comm x (D₁.point s.val)] at htri
      linarith [s.property]
    · have hd := hpair s.val t hms
      have htri := dist_triangle (D₂.point t) (D₁.point s.val) x
      rw [dist_comm (D₂.point t) (D₁.point s.val)] at htri
      exact ⟨⟨t, by linarith [s.property]⟩, rfl⟩
  choose f hf using hfwd
  have hinj : Function.Injective f := by
    intro s₁ s₂ heq
    apply Subtype.ext
    have h1' : m.symm (f s₂).val = some s₁.val :=
      (m.eq_some_iff (a := s₁.val) (b := (f s₂).val)).mpr (by rw [hf s₁, heq])
    have h2' : m.symm (f s₂).val = some s₂.val :=
      (m.eq_some_iff (a := s₂.val) (b := (f s₂).val)).mpr (hf s₂)
    exact Option.some.inj (h1'.symm.trans h2')
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact @Fintype.card_le_of_injective A B instFA instFB f hinj

private lemma exists_fast_subseq {δ : ℕ → ℝ}
    (hδ_lim : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, δ (φ m) ≤ (1 / 2 : ℝ) ^ (m + 2) := by
  classical
  have hex : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N, δ k < (1 / 2 : ℝ) ^ (m + 2) := fun m ↦
    Filter.eventually_atTop.mp ((tendsto_order.mp hδ_lim).right _ (by positivity))
  let N : ℕ → ℕ := fun m ↦ Nat.find (hex m)
  let φ : ℕ → ℕ := Nat.rec (N 0) fun m prev ↦ max (prev + 1) (N (m + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ fun m ↦ ?_, fun m ↦ ?_⟩
  · change φ m < max (φ m + 1) (N (m + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  · cases m with
    | zero =>
      exact (Nat.find_spec (hex 0) (N 0) le_rfl).le
    | succ m =>
      exact (Nat.find_spec (hex (m + 1)) (max (φ m + 1) (N (m + 1))) (le_max_right _ _)).le

/-- **Bottleneck Cauchy completeness**: every sequence of persistence diagrams
$(D_k)_{k \in \mathbb{N}}$ satisfying `IsBottleneckMatched (D k) (D m) (δ k)` for all $k \le m$
with $\delta_k \ge 0$ and $\delta_k \to 0$ admits a limiting persistence diagram $D_\infty$
satisfying `IsBottleneckMatched (D k) DLim (δ k)` for all $k \in \mathbb{N}$. -/
theorem exists_limit_of_cauchy (D : ℕ → LocallyFiniteDiagram) {δ : ℕ → ℝ}
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (hδ_lim : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hD : ∀ k m : ℕ, k ≤ m → IsBottleneckMatched (D k) (D m) (δ k)) :
    ∃ DLim : LocallyFiniteDiagram, ∀ k : ℕ, IsBottleneckMatched (D k) DLim (δ k) := by
  classical
  obtain ⟨φ, hφ_mono, hφ_bound⟩ := exists_fast_subseq hδ_lim
  let E : ℕ → LocallyFiniteDiagram := fun m ↦ D (φ m)
  let ε : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m + 2)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by dsimp [ε]; positivity
  have hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun m ↦ ?_, fun b hb ↦ ?_⟩
    · have hpos := hε_pos m
      linarith
    · obtain ⟨K, hK⟩ := exists_nat_gt (1 / b)
      refine Filter.eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩
      have h1 : 1 < (K : ℝ) * b := (div_lt_iff₀ hb).mp hK
      have hKm : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have hpow_nat : m + 2 < 2 ^ (m + 2) := Nat.lt_two_pow_self
      have hpow_real : (m : ℝ) + 2 < (2 : ℝ) ^ (m + 2) := by exact_mod_cast hpow_nat
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
      have hb_nonneg : 0 ≤ b := hb.le
      have hmul : 1 < (2 : ℝ) ^ (m + 2) * b := by nlinarith
      change (1 / 2 : ℝ) ^ (m + 2) < b
      rw [one_div_pow, div_lt_iff₀ h2pos]
      linarith
  have hE : ∀ m n : ℕ, m ≤ n → IsBottleneckMatched (E m) (E n) (ε m) := fun m n hmn ↦
    (hD (φ m) (φ n) (hφ_mono.monotone hmn)).mono (hφ_bound m)
  have hbdd : ∀ (x : ℝ × ℝ) (ρ : ℝ), 0 < ρ → 2 * (2 * ρ) < x.2 - x.1 →
      ∃ B : ℕ, ∀ᶠ n in Filter.atTop, ballCount (E n) x ρ ≤ B := by
    intro x ρ hρ hx
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hε_lim).right ρ hρ)
    refine ⟨ballCount (E m₀) x (2 * ρ), Filter.eventually_atTop.mpr ⟨m₀, fun n hn ↦ ?_⟩⟩
    exact ballCount_le_of_isBottleneckMatched (hE m₀ n hn).symm hρ (by linarith [hm₀ m₀ le_rfl]) hx
  have hfreq_bdd : ∀ (x : ℝ × ℝ) (ρ : ℝ), 0 < ρ → 2 * (2 * ρ) < x.2 - x.1 →
      ∃ B : ℕ, ∃ᶠ n in Filter.atTop, ballCount (E n) x ρ ≤ B := fun x ρ hρ hx ↦ by
    obtain ⟨B, hB⟩ := hbdd x ρ hρ hx
    exact ⟨B, hB.frequently⟩
  let U : ∀ (x : ℝ × ℝ) (ρ : ℝ), 0 < ρ → 2 * (2 * ρ) < x.2 - x.1 → ℕ :=
    fun x ρ hρ hx ↦ Nat.find (hbdd x ρ hρ hx)
  let L : ∀ (x : ℝ × ℝ) (ρ : ℝ), 0 < ρ → 2 * (2 * ρ) < x.2 - x.1 → ℕ :=
    fun x ρ hρ hx ↦ Nat.find (hfreq_bdd x ρ hρ hx)
  have hLU : ∀ (x : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hx : 2 * (2 * ρ) < x.2 - x.1),
      L x ρ hρ hx ≤ U x ρ hρ hx := fun x ρ hρ hx ↦
    Nat.find_le (Nat.find_spec (hbdd x ρ hρ hx)).frequently
  have hUL : ∀ (x : ℝ × ℝ) (ρ₁ ρ₂ : ℝ) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
      (hx₂ : 2 * (2 * ρ₂) < x.2 - x.1),
      U x ρ₁ hρ₁ (by linarith) ≤ L x ρ₂ (hρ₁.trans hρ₁₂) hx₂ := by
    intro x ρ₁ ρ₂ hρ₁ hρ₁₂ hx₂
    have hρ₂ : 0 < ρ₂ := hρ₁.trans hρ₁₂
    have hx₁ : 2 * (2 * ρ₁) < x.2 - x.1 := by linarith
    have hev_eps : ∀ᶠ m in Filter.atTop, ε m < ρ₂ - ρ₁ :=
      (tendsto_order.mp hε_lim).right (ρ₂ - ρ₁) (sub_pos.mpr hρ₁₂)
    have hfreq_L : ∃ᶠ m in Filter.atTop, ballCount (E m) x ρ₂ ≤ L x ρ₂ hρ₂ hx₂ :=
      Nat.find_spec (hfreq_bdd x ρ₂ hρ₂ hx₂)
    rcases (hfreq_L.and_eventually hev_eps).exists with ⟨m, hmL, hmeps⟩
    refine Nat.find_le (Filter.eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩)
    exact (ballCount_le_of_isBottleneckMatched (hE m n hn).symm hρ₁ (ρ₂ := ρ₂)
      (by linarith) (by linarith)).trans hmL
  have hU_mono : ∀ (x : ℝ × ℝ) (ρ₁ ρ₂ : ℝ) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
      (hx₂ : 2 * (2 * ρ₂) < x.2 - x.1),
      U x ρ₁ hρ₁ (by linarith) ≤ U x ρ₂ (hρ₁.trans_le hρ₁₂) hx₂ := by
    intro x ρ₁ ρ₂ hρ₁ hρ₁₂ hx₂
    rcases eq_or_lt_of_le hρ₁₂ with rfl | hlt
    · exact le_rfl
    · exact (hUL x ρ₁ ρ₂ hρ₁ hlt hx₂).trans (hLU x ρ₂ (hρ₁.trans hlt) hx₂)
  have hex_min : ∀ x : ℝ × ℝ, x.1 < x.2 →
      ∃ N : ℕ, ∃ ρ : ℝ, ∃ hρ : 0 < ρ, ∃ hx : 2 * (2 * ρ) < x.2 - x.1, U x ρ hρ hx = N := by
    intro x hx
    have hρ : 0 < (x.2 - x.1) / 8 := by linarith
    have h8 : 2 * (2 * ((x.2 - x.1) / 8)) < x.2 - x.1 := by linarith
    exact ⟨U x ((x.2 - x.1) / 8) hρ h8, (x.2 - x.1) / 8, hρ, h8, rfl⟩
  let M : ∀ x : ℝ × ℝ, x.1 < x.2 → ℕ := fun x hx ↦ Nat.find (hex_min x hx)
  have hM_spec : ∀ (x : ℝ × ℝ) (hx : x.1 < x.2),
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ 2 * (2 * ρ₀) < x.2 - x.1 ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ᶠ n in Filter.atTop, ballCount (E n) x ρ = M x hx := by
    intro x hx
    rcases Nat.find_spec (hex_min x hx) with ⟨ρ₀, hρ₀, hx₀, hU₀⟩
    refine ⟨ρ₀, hρ₀, hx₀, fun ρ hρ hρ_lt ↦ ?_⟩
    have hxρ : 2 * (2 * ρ) < x.2 - x.1 := by linarith
    have hmin_le : M x hx ≤ U x (ρ / 2) (by linarith) (by linarith) :=
      Nat.find_le ⟨ρ / 2, by linarith, by linarith, rfl⟩
    have hchain : M x hx ≤ L x ρ hρ hxρ ∧ L x ρ hρ hxρ ≤ U x ρ hρ hxρ ∧ U x ρ hρ hxρ ≤ M x hx :=
      ⟨hmin_le.trans (hUL x (ρ / 2) ρ (by linarith) (by linarith) hxρ),
        hLU x ρ hρ hxρ,
        (hU_mono x ρ ρ₀ hρ hρ_lt.le hx₀).trans hU₀.le⟩
    have hL_eq : L x ρ hρ hxρ = M x hx := by omega
    have hU_eq : U x ρ hρ hxρ = M x hx := by omega
    have hev_le : ∀ᶠ n in Filter.atTop, ballCount (E n) x ρ ≤ M x hx :=
      hU_eq ▸ Nat.find_spec (hbdd x ρ hρ hxρ)
    have hev_ge : ∀ᶠ n in Filter.atTop, M x hx ≤ ballCount (E n) x ρ := by
      rcases Nat.eq_zero_or_pos (M x hx) with h0 | hpos
      · exact Filter.Eventually.of_forall fun _ ↦ h0 ▸ Nat.zero_le _
      · have hnot : ¬ ∃ᶠ n in Filter.atTop, ballCount (E n) x ρ ≤ M x hx - 1 := by
          have hpos_L : 0 < L x ρ hρ hxρ := hL_eq ▸ hpos
          rw [← hL_eq]
          exact Nat.find_min (hfreq_bdd x ρ hρ hxρ) (Nat.sub_lt hpos_L Nat.zero_lt_one)
        rw [Filter.not_frequently] at hnot
        refine hnot.mono fun n hn ↦ by omega
    filter_upwards [hev_le, hev_ge] with n h1 h2
    exact le_antisymm h1 h2
  choose ρ₀ hρ₀_pos hρ₀_lt hρ₀_ev using hM_spec
  have hfin_pers : ∀ c : ℝ, 0 < c →
      {x : ℝ × ℝ | c < x.2 - x.1 ∧ 0 < if hx : x.1 < x.2 then M x hx else 0}.Finite := by
    intro c hc
    obtain ⟨m, hm_eps⟩ := (tendsto_order.mp hε_lim).right (c / 8) (by positivity) |>.exists
    have hfinSm := (E m).finite_supp_pers_gt (c / 4) (by positivity)
    let K : ℕ := ∑ q ∈ hfinSm.toFinset, (E m).mult q
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (K + 1)
    suffices hcard_le : F.card ≤ K by omega
    have hF_prop : ∀ x ∈ F, c < x.2 - x.1 ∧ ∃ hx : x.1 < x.2, 0 < M x hx := by
      intro x hxF
      have hmem : x ∈ {x : ℝ × ℝ | c < x.2 - x.1 ∧ 0 < if hx : x.1 < x.2 then M x hx else 0} :=
        hF_sub hxF
      simp only [Set.mem_ofPred_eq] at hmem
      by_cases hxlt : x.1 < x.2
      · rw [dite_eq_left hxlt] at hmem
        exact ⟨hmem.1, hxlt, hmem.2⟩
      · rw [dite_eq_right hxlt] at hmem
        omega
    let gaps : Finset ℝ :=
      (F.biUnion fun x ↦ if hx : x.1 < x.2 then {ρ₀ x hx / 2} else ∅) ∪
        ((F ×ˢ F).biUnion fun p ↦ if p.1 ≠ p.2 then {dist p.1 p.2 / 3} else ∅) ∪ {c / 8}
    have hgaps_ne : gaps.Nonempty := ⟨c / 8, by simp [gaps]⟩
    let ρ : ℝ := gaps.inf' hgaps_ne (fun z ↦ z)
    have hρ_pos : 0 < ρ := by
      rw [Finset.lt_inf'_iff]
      intro g hg
      simp only [gaps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product,
        Finset.mem_singleton] at hg
      rcases hg with (⟨x, _, hx_g⟩ | ⟨⟨x₁, x₂⟩, _, hp_g⟩) | rfl
      · split_ifs at hx_g with hxlt
        · simp only [Finset.mem_singleton] at hx_g
          subst hx_g
          linarith [hρ₀_pos x hxlt]
        · simp at hx_g
      · split_ifs at hp_g with hne
        · simp only [Finset.mem_singleton] at hp_g
          subst hp_g
          exact div_pos (dist_pos.mpr hne) (by norm_num)
        · simp at hp_g
      · positivity
    have hρ_le_c : ρ ≤ c / 8 := Finset.inf'_le (fun z ↦ z) (by simp [gaps])
    have hev_eps : ∀ᶠ n in Filter.atTop, ε n < ρ := (tendsto_order.mp hε_lim).right ρ hρ_pos
    have hev_F : ∀ᶠ n in Filter.atTop, ∀ x ∈ F,
        ∃ hx : x.1 < x.2, ballCount (E n) x ρ = M x hx := by
      rw [Filter.eventually_all_finset]
      intro x hxF
      obtain ⟨_, hxlt, _⟩ := hF_prop x hxF
      have hρ_lt : ρ < ρ₀ x hxlt := by
        have hle : ρ ≤ ρ₀ x hxlt / 2 := by
          refine Finset.inf'_le (fun z ↦ z) ?_
          simp only [gaps, Finset.mem_union, Finset.mem_biUnion]
          exact Or.inl (Or.inl ⟨x, hxF,
            by rw [dite_eq_left hxlt]; exact Finset.mem_singleton.mpr rfl⟩)
        linarith [hρ₀_pos x hxlt]
      filter_upwards [hρ₀_ev x hxlt ρ hρ_pos hρ_lt] with n hn
      exact ⟨hxlt, hn⟩
    rcases (hev_eps.and (hev_F.and (Filter.eventually_ge_atTop m))).exists with
      ⟨n, hn_eps, hn_F, hmn⟩
    let SmSlot := Σ q : hfinSm.toFinset, Fin ((E m).mult q.val)
    have hcard_Sm : Fintype.card SmSlot = K := by
      rw [Fintype.card_sigma]
      simp [K, Finset.sum_attach]
    rcases hE m n hmn with ⟨_, m_mn, hpair, _, hright⟩
    let U := {s : (E n).Slot // ∃ x ∈ F, dist ((E n).point s) x < ρ}
    have hU_to_Sm : ∀ s : U, ∃ t : SmSlot, m_mn.symm s.val = some ⟨t.1.val, t.2⟩ := by
      intro s
      rcases s.property with ⟨x, hxF, hsx⟩
      obtain ⟨hxc, _, _⟩ := hF_prop x hxF
      have hs_pers : c / 2 < ((E n).point s.val).2 - ((E n).point s.val).1 := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hsx
        have h1 : |((E n).point s.val).1 - x.1| < ρ := lt_of_le_of_lt (le_max_left _ _) hsx
        have h2 : |((E n).point s.val).2 - x.2| < ρ := lt_of_le_of_lt (le_max_right _ _) hsx
        rw [abs_lt] at h1 h2
        linarith
      rcases hms : m_mn.symm s.val with _ | t
      · have hdiag := hright s.val hms
        rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr ((E n).point_fst_lt_snd s.val))] at hdiag
        linarith
      · have hd := hpair t s.val ((m_mn.eq_some_iff (a := t) (b := s.val)).mp hms)
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
        have h1 : |((E m).point t).1 - ((E n).point s.val).1| ≤ ε m := (le_max_left _ _).trans hd
        have h2 : |((E m).point t).2 - ((E n).point s.val).2| ≤ ε m := (le_max_right _ _).trans hd
        rw [abs_le] at h1 h2
        have ht_mem : (E m).point t ∈ hfinSm.toFinset :=
          hfinSm.mem_toFinset.mpr ⟨Fin.pos t.2, by linarith⟩
        exact ⟨⟨⟨(E m).point t, ht_mem⟩, t.2⟩, rfl⟩
    choose g hg using hU_to_Sm
    have hg_inj : Function.Injective g := by
      intro s₁ s₂ heq
      apply Subtype.ext
      have h1 : m_mn ⟨(g s₂).1.val, (g s₂).2⟩ = some s₁.val :=
        (m_mn.eq_some_iff (a := ⟨(g s₂).1.val, (g s₂).2⟩) (b := s₁.val)).mp
          (by rw [← heq]; exact hg s₁)
      have h2 : m_mn ⟨(g s₂).1.val, (g s₂).2⟩ = some s₂.val :=
        (m_mn.eq_some_iff (a := ⟨(g s₂).1.val, (g s₂).2⟩) (b := s₂.val)).mp (hg s₂)
      exact Option.some.inj (h1.symm.trans h2)
    let Ux : F → Type := fun x ↦ {s : (E n).Slot // dist ((E n).point s) x.val < ρ}
    have hdisj : ∀ (x₁ x₂ : F) (s : (E n).Slot),
        dist ((E n).point s) x₁.val < ρ → dist ((E n).point s) x₂.val < ρ → x₁ = x₂ := by
      intro x₁ x₂ s h1 h2
      apply Subtype.ext
      by_contra hne
      have hsep : ρ ≤ dist x₁.val x₂.val / 3 := by
        refine Finset.inf'_le (fun z ↦ z) ?_
        simp only [gaps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
        exact Or.inl (Or.inr ⟨(x₁.val, x₂.val), ⟨x₁.property, x₂.property⟩,
          by rw [ite_eq_left hne]; exact Finset.mem_singleton_self _⟩)
      have htri := dist_triangle x₁.val ((E n).point s) x₂.val
      rw [dist_comm x₁.val ((E n).point s)] at htri
      linarith
    let embU : (Σ x : F, Ux x) → U := fun ⟨x, s⟩ ↦ ⟨s.val, ⟨x.val, x.property, s.property⟩⟩
    have hembU_inj : Function.Injective embU := by
      rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ heq
      have hs_eq : s₁.val = s₂.val := congrArg Subtype.val heq
      have hx_eq : x₁ = x₂ := hdisj x₁ x₂ s₁.val s₁.property (hs_eq ▸ s₂.property)
      subst hx_eq
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hs_eq))
    have hcard_Ux : ∀ x : F, Nat.card (Ux x) = M x.val (hF_prop x.val x.property).2.1 := by
      intro x
      obtain ⟨hxc, hxlt, _⟩ := hF_prop x.val x.property
      obtain ⟨hxlt', hbc⟩ := hn_F x.val x.property
      rw [← hbc, ballCount_eq_card_slots (E n) x.val ρ (by linarith)]
    have hUx_fin : ∀ x : F, Finite (Ux x) := fun x ↦ by
      obtain ⟨hxc, _, _⟩ := hF_prop x.val x.property
      have hfinUx : {q ∈ (E n).supp | dist q x.val < ρ}.Finite :=
        ((E n).finite_supp_pers_gt (x.val.2 - x.val.1 - 2 * ρ) (by linarith)).subset
          fun q ⟨hq, hd⟩ ↦ by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
            have ha : |q.1 - x.val.1| < ρ := lt_of_le_of_lt (le_max_left _ _) hd
            have hb : |q.2 - x.val.2| < ρ := lt_of_le_of_lt (le_max_right _ _) hd
            rw [abs_lt] at ha hb
            exact ⟨hq, by linarith⟩
      let eUx : Ux x ≃ Σ q : hfinUx.toFinset, Fin ((E n).mult q.val) :=
        { toFun := fun s ↦ ⟨⟨s.val.1, hfinUx.mem_toFinset.mpr ⟨Fin.pos s.val.2, s.property⟩⟩,
            s.val.2⟩
          invFun := fun u ↦ ⟨⟨u.1.val, u.2⟩, (hfinUx.mem_toFinset.mp u.1.property).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let instFUx : Fintype (Ux x) := Fintype.ofEquiv _ eUx.symm
      exact @Fintype.finite _ instFUx
    let instFUx_all : ∀ x : F, Fintype (Ux x) := fun x ↦ @Fintype.ofFinite _ (hUx_fin x)
    let instFSig : Fintype (Σ x : F, Ux x) := sigmaFintype inferInstance instFUx_all
    have hF_le : F.card ≤ ∑ x : F, M x.val (hF_prop x.val x.property).2.1 := by
      calc
        F.card = ∑ _ : F, 1 := by simp
        _ ≤ ∑ x : F, M x.val (hF_prop x.val x.property).2.1 :=
          Finset.sum_le_sum fun x _ ↦ (hF_prop x.val x.property).2.2
    have hsum_le : ∑ x : F, M x.val (hF_prop x.val x.property).2.1 ≤ K := by
      have hcard_sig : @Fintype.card (Σ x : F, Ux x) instFSig =
          ∑ x : F, M x.val (hF_prop x.val x.property).2.1 := by
        rw [@Fintype.card_sigma (↥F) Ux inferInstance instFUx_all]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Nat.card_eq_fintype_card, hcard_Ux x]
      rw [← hcard_sig, ← hcard_Sm]
      exact @Fintype.card_le_of_injective (Σ x : F, Ux x) SmSlot instFSig _
        (g ∘ embU) (hg_inj.comp hembU_inj)
    exact hF_le.trans hsum_le
  let DLim : LocallyFiniteDiagram :=
    { mult := fun x ↦ if hx : x.1 < x.2 then M x hx else 0
      lt_of_mult_pos := fun x h ↦ by
        by_contra hnot
        rw [dite_eq_right hnot] at h
        omega
      finite_pers_gt := hfin_pers }
  have hDLim_mult : ∀ (x : ℝ × ℝ) (hx : x.1 < x.2), DLim.mult x = M x hx := fun x hx ↦
    dite_eq_left hx
  have hEm_match : ∀ m : ℕ, IsBottleneckMatched (E m) DLim (3 * ε m) := by
    intro m
    have hfinF := DLim.finite_supp_dist_diagonalProj_gt (ε m) (hε_pos m)
    let F : Finset (ℝ × ℝ) := hfinF.toFinset
    let gaps : Finset ℝ :=
      (F.biUnion fun x ↦ if hx : x.1 < x.2 then {ρ₀ x hx / 2} else ∅) ∪
        ((F ×ˢ F).biUnion fun p ↦ if p.1 ≠ p.2 then {dist p.1 p.2 / 3} else ∅) ∪ {ε m / 4}
    have hgaps_ne : gaps.Nonempty := ⟨ε m / 4, by simp [gaps]⟩
    let ρ : ℝ := gaps.inf' hgaps_ne (fun z ↦ z)
    have hρ_pos : 0 < ρ := by
      rw [Finset.lt_inf'_iff]
      intro g hg
      simp only [gaps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product,
        Finset.mem_singleton] at hg
      rcases hg with (⟨x, _, hx_g⟩ | ⟨⟨x₁, x₂⟩, _, hp_g⟩) | rfl
      · split_ifs at hx_g with hxlt
        · simp only [Finset.mem_singleton] at hx_g
          subst hx_g
          linarith [hρ₀_pos x hxlt]
        · simp at hx_g
      · split_ifs at hp_g with hne
        · simp only [Finset.mem_singleton] at hp_g
          subst hp_g
          exact div_pos (dist_pos.mpr hne) (by norm_num)
        · simp at hp_g
      · linarith [hε_pos m]
    have hρ_le_eps : ρ ≤ ε m / 4 := Finset.inf'_le (fun z ↦ z) (by simp [gaps])
    have hρ_lt_F : ∀ x ∈ F, ∃ hx : x.1 < x.2, ρ < ρ₀ x hx := by
      intro x hxF
      have hxsupp : x ∈ DLim.supp := (hfinF.mem_toFinset.mp hxF).1
      have hxlt : x.1 < x.2 := DLim.lt_of_mem_supp hxsupp
      have hle : ρ ≤ ρ₀ x hxlt / 2 := by
        refine Finset.inf'_le (fun z ↦ z) ?_
        simp only [gaps, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inl (Or.inl ⟨x, hxF, by rw [dite_eq_left hxlt]; exact Finset.mem_singleton_self _⟩)
      exact ⟨hxlt, by linarith [hρ₀_pos x hxlt]⟩
    have hclaimA : ∃ N : ℕ, ∀ n ≥ N, ∀ s : (E n).Slot,
        2 * ε m < dist ((E n).point s) (diagonalProj ((E n).point s)) →
        ∃ x ∈ F, dist ((E n).point s) x < ρ := by
      by_contra hnot
      push Not at hnot
      have hnot' : ∀ k : ℕ, ∃ n ≥ max m k, ∃ s : (E n).Slot,
          2 * ε m < dist ((E n).point s) (diagonalProj ((E n).point s)) ∧
          ∀ x ∈ F, ρ ≤ dist ((E n).point s) x := fun k ↦ hnot (max m k)
      choose n_seq hn_ge s_seq hs_diag hs_far using hnot'
      have hfinH := (E m).finite_supp_dist_diagonalProj_gt (ε m) (hε_pos m)
      let H := Σ q : hfinH.toFinset, Fin ((E m).mult q.val)
      let instFH : Fintype H := sigmaFintype inferInstance (fun _ ↦ Fin.fintype _)
      have hfinH_type : Finite H := @Fintype.finite _ instFH
      have htoH : ∀ k : ℕ, ∃ t : H, ∃ m_mn : (E m).Slot ≃. (E (n_seq k)).Slot,
          (∀ a b, m_mn a = some b → dist ((E m).point a) ((E (n_seq k)).point b) ≤ ε m) ∧
          m_mn.symm (s_seq k) = some ⟨t.1.val, t.2⟩ := by
        intro k
        rcases hE m (n_seq k) ((le_max_left m k).trans (hn_ge k)) with ⟨_, m_mn, hpair, _, hright⟩
        rcases hms : m_mn.symm (s_seq k) with _ | t
        · linarith [hright (s_seq k) hms, hs_diag k]
        · have hd := hpair t (s_seq k) ((m_mn.eq_some_iff (a := t) (b := s_seq k)).mp hms)
          have htri := dist_triangle ((E (n_seq k)).point (s_seq k)) ((E m).point t)
            (diagonalProj ((E m).point t))
          have hproj := dist_diagonalProj_le_of_mem_diagonal ((E (n_seq k)).point (s_seq k))
            (diagonalProj_mem_diagonal ((E m).point t))
          rw [dist_comm ((E (n_seq k)).point (s_seq k)) ((E m).point t)] at htri
          have ht_gt : ε m < dist ((E m).point t) (diagonalProj ((E m).point t)) := by
            linarith [hs_diag k]
          have ht_mem : (E m).point t ∈ hfinH.toFinset :=
            hfinH.mem_toFinset.mpr ⟨Fin.pos t.2, ht_gt⟩
          exact ⟨⟨⟨(E m).point t, ht_mem⟩, t.2⟩, m_mn, hpair, hms⟩
      choose t_seq m_seq hm_pair hm_symm using htoH
      obtain ⟨t₀, ht₀⟩ := @Finite.exists_infinite_fiber ℕ H inferInstance hfinH_type t_seq
      have hfreq : ∃ᶠ k in Filter.atTop, t_seq k = t₀ :=
        Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp ht₀)
      obtain ⟨ψ, hψ_mono, hψ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hcomp : IsCompact (Metric.closedBall ((E m).point ⟨t₀.1.val, t₀.2⟩) (ε m)) :=
        isCompact_closedBall _ _
      have hmem : ∀ j : ℕ, (E (n_seq (ψ j))).point (s_seq (ψ j)) ∈
          Metric.closedBall ((E m).point ⟨t₀.1.val, t₀.2⟩) (ε m) := by
        intro j
        rw [Metric.mem_closedBall, dist_comm]
        have h1 := hm_symm (ψ j)
        rw [hψ_eq j] at h1
        exact hm_pair (ψ j) ⟨t₀.1.val, t₀.2⟩ (s_seq (ψ j))
          (((m_seq (ψ j)).eq_some_iff (a := ⟨t₀.1.val, t₀.2⟩) (b := s_seq (ψ j))).mp h1)
      obtain ⟨x, hx_closed, φ', hφ'_mono, hφ'_lim⟩ := hcomp.tendsto_subseq hmem
      have hx_diag : 2 * ε m ≤ dist x (diagonalProj x) := by
        have hdiag_lim : Filter.Tendsto
            (fun j ↦ dist ((E (n_seq (ψ (φ' j)))).point (s_seq (ψ (φ' j))))
              (diagonalProj ((E (n_seq (ψ (φ' j)))).point (s_seq (ψ (φ' j))))))
            Filter.atTop (nhds (dist x (diagonalProj x))) :=
          (continuous_dist.tendsto (x, diagonalProj x)).comp
            (hφ'_lim.prodMk_nhds ((continuous_diagonalProj.tendsto x).comp hφ'_lim))
        exact ge_of_tendsto hdiag_lim (Filter.Eventually.of_forall fun j ↦ (hs_diag (ψ (φ' j))).le)
      have hx_lt : x.1 < x.2 := by
        have hx_ball := Metric.mem_closedBall.mp hx_closed
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hx_ball
        have h1 : |x.1 - ((E m).point ⟨t₀.1.val, t₀.2⟩).1| ≤ ε m := (le_max_left _ _).trans hx_ball
        have h2 : |x.2 - ((E m).point ⟨t₀.1.val, t₀.2⟩).2| ≤ ε m := (le_max_right _ _).trans hx_ball
        rw [abs_le] at h1 h2
        have ht₀_gt : ε m < dist ((E m).point ⟨t₀.1.val, t₀.2⟩)
            (diagonalProj ((E m).point ⟨t₀.1.val, t₀.2⟩)) := (hfinH.mem_toFinset.mp t₀.1.property).2
        rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr ((E m).point_fst_lt_snd ⟨t₀.1.val, t₀.2⟩))]
          at ht₀_gt
        linarith
      have hx_in_F : x ∈ F := by
        rw [hfinF.mem_toFinset]
        refine ⟨?_, by linarith [hε_pos m]⟩
        rw [LocallyFiniteDiagram.mem_supp_iff, hDLim_mult x hx_lt]
        let r : ℝ := ρ₀ x hx_lt / 2
        have hr : 0 < r := by dsimp [r]; linarith [hρ₀_pos x hx_lt]
        have hr_lt : r < ρ₀ x hx_lt := by dsimp [r]; linarith [hρ₀_pos x hx_lt]
        have hxr : 2 * (2 * r) < x.2 - x.1 := by dsimp [r]; linarith [hρ₀_lt x hx_lt]
        have hn_tend : Filter.Tendsto (fun j : ℕ ↦ n_seq (ψ (φ' j))) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop]
          intro b
          filter_upwards [Filter.eventually_ge_atTop b] with j hj
          have h1 : j ≤ ψ (φ' j) := (hψ_mono.comp hφ'_mono).id_le j
          exact hj.trans (h1.trans ((le_max_right m (ψ (φ' j))).trans (hn_ge (ψ (φ' j)))))
        have hev_ball := hn_tend.eventually (hρ₀_ev x hx_lt r hr hr_lt)
        have hev_close : ∀ᶠ j in Filter.atTop,
            dist ((E (n_seq (ψ (φ' j)))).point (s_seq (ψ (φ' j)))) x < r :=
          (tendsto_order.mp ((continuous_dist.tendsto (x, x)).comp
            (hφ'_lim.prodMk_nhds tendsto_const_nhds) |>.trans (by simp))).right r hr
        rcases (hev_close.and hev_ball).exists with ⟨j, hj_close, hj_eq⟩
        rw [← hj_eq, ballCount_eq_card_slots (E (n_seq (ψ (φ' j)))) x r (by linarith)]
        have hfinU : {q ∈ (E (n_seq (ψ (φ' j)))).supp | dist q x < r}.Finite :=
          ((E (n_seq (ψ (φ' j)))).finite_supp_pers_gt (x.2 - x.1 - 2 * r) (by linarith)).subset
            fun q ⟨hq, hd⟩ ↦ by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
              have ha : |q.1 - x.1| < r := lt_of_le_of_lt (le_max_left _ _) hd
              have hb : |q.2 - x.2| < r := lt_of_le_of_lt (le_max_right _ _) hd
              rw [abs_lt] at ha hb
              exact ⟨hq, by linarith⟩
        let eU : {u : (E (n_seq (ψ (φ' j)))).Slot //
              dist ((E (n_seq (ψ (φ' j)))).point u) x < r} ≃
            Σ q : hfinU.toFinset, Fin ((E (n_seq (ψ (φ' j)))).mult q.val) :=
          { toFun := fun u ↦ ⟨⟨u.val.1, hfinU.mem_toFinset.mpr ⟨Fin.pos u.val.2, u.property⟩⟩,
              u.val.2⟩
            invFun := fun v ↦ ⟨⟨v.1.val, v.2⟩, (hfinU.mem_toFinset.mp v.1.property).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr eU, Nat.card_eq_fintype_card, Fintype.card_pos_iff]
        exact ⟨eU ⟨s_seq (ψ (φ' j)), hj_close⟩⟩
      have hev_lt_rho : ∀ᶠ j in Filter.atTop,
          dist ((E (n_seq (ψ (φ' j)))).point (s_seq (ψ (φ' j)))) x < ρ :=
        (tendsto_order.mp ((continuous_dist.tendsto (x, x)).comp
          (hφ'_lim.prodMk_nhds tendsto_const_nhds) |>.trans (by simp))).right ρ hρ_pos
      rcases hev_lt_rho.exists with ⟨j, hj_lt⟩
      exact not_lt_of_ge (hs_far (ψ (φ' j)) x hx_in_F) hj_lt
    obtain ⟨N₁, hN₁⟩ := hclaimA
    have hev_F : ∀ᶠ n in Filter.atTop, ∀ x ∈ F,
        ∃ hx : x.1 < x.2, ballCount (E n) x ρ = M x hx := by
      rw [Filter.eventually_all_finset]
      intro x hxF
      obtain ⟨hxlt, hρ_lt⟩ := hρ_lt_F x hxF
      filter_upwards [hρ₀_ev x hxlt ρ hρ_pos hρ_lt] with n hn
      exact ⟨hxlt, hn⟩
    rcases (hev_F.and ((Filter.eventually_ge_atTop N₁).and (Filter.eventually_ge_atTop m))).exists
      with ⟨n, hn_F, hn_N₁, hmn⟩
    have hdisj : ∀ (x₁ x₂ : F) (s : (E n).Slot),
        dist ((E n).point s) x₁.val < ρ → dist ((E n).point s) x₂.val < ρ → x₁ = x₂ := by
      intro x₁ x₂ s h1 h2
      apply Subtype.ext
      by_contra hne
      have hsep : ρ ≤ dist x₁.val x₂.val / 3 := by
        refine Finset.inf'_le (fun z ↦ z) ?_
        simp only [gaps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
        exact Or.inl (Or.inr ⟨(x₁.val, x₂.val), ⟨x₁.property, x₂.property⟩,
          by rw [ite_eq_left hne]; exact Finset.mem_singleton_self _⟩)
      have htri := dist_triangle x₁.val ((E n).point s) x₂.val
      rw [dist_comm x₁.val ((E n).point s)] at htri
      linarith
    have hbij_x : ∀ x : F, {s : (E n).Slot // dist ((E n).point s) x.val < ρ} ≃
        {u : DLim.Slot // DLim.point u = x.val} := by
      intro x
      have hxlt : x.val.1 < x.val.2 := DLim.lt_of_mem_supp (hfinF.mem_toFinset.mp x.property).1
      have hbc : ballCount (E n) x.val ρ = M x.val hxlt := by
        obtain ⟨_, h⟩ := hn_F x.val x.property
        exact h
      have hx_diag : ε m < dist x.val (diagonalProj x.val) := (hfinF.mem_toFinset.mp x.property).2
      rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr hxlt)] at hx_diag
      have hfinUx : {q ∈ (E n).supp | dist q x.val < ρ}.Finite :=
        ((E n).finite_supp_pers_gt (x.val.2 - x.val.1 - 2 * ρ) (by linarith)).subset
          fun q ⟨hq, hd⟩ ↦ by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
            have ha : |q.1 - x.val.1| < ρ := lt_of_le_of_lt (le_max_left _ _) hd
            have hb : |q.2 - x.val.2| < ρ := lt_of_le_of_lt (le_max_right _ _) hd
            rw [abs_lt] at ha hb
            exact ⟨hq, by linarith⟩
      let eUx : {s : (E n).Slot // dist ((E n).point s) x.val < ρ} ≃
          Σ q : hfinUx.toFinset, Fin ((E n).mult q.val) :=
        { toFun := fun s ↦ ⟨⟨s.val.1, hfinUx.mem_toFinset.mpr ⟨Fin.pos s.val.2, s.property⟩⟩,
            s.val.2⟩
          invFun := fun u ↦ ⟨⟨u.1.val, u.2⟩, (hfinUx.mem_toFinset.mp u.1.property).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let instFUx : Fintype {s : (E n).Slot // dist ((E n).point s) x.val < ρ} :=
        Fintype.ofEquiv _ eUx.symm
      have hcard_eq : @Fintype.card _ instFUx =
          Fintype.card {u : DLim.Slot // DLim.point u = x.val} := by
        rw [← Nat.card_eq_fintype_card, ← ballCount_eq_card_slots (E n) x.val ρ (by linarith), hbc,
          DLim.card_fiberSlot x.val, hDLim_mult x.val hxlt]
      exact @Fintype.equivOfCardEq _ _ instFUx _ hcard_eq
    have hbij_congr : ∀ (x₁ x₂ : F) (hx : x₁ = x₂)
        (s₁ : {s : (E n).Slot // dist ((E n).point s) x₁.val < ρ})
        (s₂ : {s : (E n).Slot // dist ((E n).point s) x₂.val < ρ}),
        s₁.val = s₂.val → (hbij_x x₁ s₁).val = (hbij_x x₂ s₂).val := by
      rintro x₁ _ rfl s₁ s₂ hs
      exact congrArg Subtype.val (congrArg (hbij_x x₁) (Subtype.ext hs))
    have hbij_symm_congr : ∀ (x₁ x₂ : F) (hx : x₁ = x₂)
        (u₁ : {u : DLim.Slot // DLim.point u = x₁.val})
        (u₂ : {u : DLim.Slot // DLim.point u = x₂.val}),
        u₁.val = u₂.val → ((hbij_x x₁).symm u₁).val = ((hbij_x x₂).symm u₂).val := by
      rintro x₁ _ rfl u₁ u₂ hu
      exact congrArg Subtype.val (congrArg (hbij_x x₁).symm (Subtype.ext hu))
    let pickF : ∀ s : (E n).Slot, (∃ x ∈ F, dist ((E n).point s) x < ρ) → F :=
      fun _ hs ↦ ⟨hs.choose, hs.choose_spec.1⟩
    have hpickF_dist : ∀ (s : (E n).Slot) (hs : ∃ x ∈ F, dist ((E n).point s) x < ρ),
        dist ((E n).point s) (pickF s hs).val < ρ := fun _ hs ↦ hs.choose_spec.2
    have hpickF_eq : ∀ (s : (E n).Slot) (hs : ∃ x ∈ F, dist ((E n).point s) x < ρ)
        (x : F), dist ((E n).point s) x.val < ρ → pickF s hs = x :=
      fun s hs x hx ↦ hdisj (pickF s hs) x s (hpickF_dist s hs) hx
    let m_n : (E n).Slot ≃. DLim.Slot :=
      { toFun := fun s ↦
          if hs : ∃ x ∈ F, dist ((E n).point s) x < ρ then
            some (hbij_x (pickF s hs) ⟨s, hpickF_dist s hs⟩).val
          else none
        invFun := fun u ↦
          if hu : DLim.point u ∈ F then
            some ((hbij_x ⟨DLim.point u, hu⟩).symm ⟨u, rfl⟩).val
          else none
        inv := fun s u ↦ by
          constructor
          · intro hb
            split_ifs at hb with hu
            simp only [Option.some.injEq] at hb
            have hsx : dist ((E n).point s) (DLim.point u) < ρ :=
              hb ▸ ((hbij_x ⟨DLim.point u, hu⟩).symm ⟨u, rfl⟩).property
            have hs : ∃ x' ∈ F, dist ((E n).point s) x' < ρ := ⟨DLim.point u, hu, hsx⟩
            rw [dite_eq_left hs]
            apply Option.some_inj.mpr
            calc
              (hbij_x (pickF s hs) ⟨s, hpickF_dist s hs⟩).val
                = (hbij_x ⟨DLim.point u, hu⟩
                    ((hbij_x ⟨DLim.point u, hu⟩).symm ⟨u, rfl⟩)).val :=
                  hbij_congr (pickF s hs) ⟨DLim.point u, hu⟩
                    (hpickF_eq s hs ⟨DLim.point u, hu⟩ hsx) _ _ hb.symm
              _ = u := congrArg Subtype.val ((hbij_x ⟨DLim.point u, hu⟩).apply_symm_apply ⟨u, rfl⟩)
          · intro hf
            split_ifs at hf with hs
            simp only [Option.some.injEq] at hf
            have hu_eq : DLim.point u = (pickF s hs).val :=
              hf ▸ (hbij_x (pickF s hs) ⟨s, hpickF_dist s hs⟩).property
            have hu : DLim.point u ∈ F := hu_eq ▸ (pickF s hs).property
            rw [dite_eq_left hu]
            apply Option.some_inj.mpr
            calc
              ((hbij_x ⟨DLim.point u, hu⟩).symm ⟨u, rfl⟩).val
                = ((hbij_x (pickF s hs)).symm
                    (hbij_x (pickF s hs) ⟨s, hpickF_dist s hs⟩)).val :=
                  hbij_symm_congr ⟨DLim.point u, hu⟩ (pickF s hs)
                    (Subtype.ext hu_eq) _ _ hf.symm
              _ = s := congrArg Subtype.val
                  ((hbij_x (pickF s hs)).symm_apply_apply ⟨s, hpickF_dist s hs⟩) }
    have hmn_match : IsBottleneckMatched (E n) DLim (2 * ε m) := by
      refine ⟨by linarith [hε_pos m], m_n, ?_, ?_, ?_⟩
      · intro s u hsu
        change (if hs : ∃ x ∈ F, dist ((E n).point s) x < ρ then
          some (hbij_x (pickF s hs) ⟨s, hpickF_dist s hs⟩).val else none) = some u at hsu
        split_ifs at hsu with hs
        simp only [Option.some.injEq] at hsu
        have hu_pt : DLim.point u = (pickF s hs).val :=
          hsu ▸ (hbij_x (pickF s hs) ⟨s, hpickF_dist s hs⟩).property
        rw [hu_pt]
        linarith [hpickF_dist s hs, hε_pos m]
      · intro s hs_none
        change (if hs : ∃ x ∈ F, dist ((E n).point s) x < ρ then
          some (hbij_x (pickF s hs) ⟨s, hpickF_dist s hs⟩).val else none) = none at hs_none
        split_ifs at hs_none with hs
        by_contra hgt
        push Not at hgt
        obtain ⟨x, hxF, hsx⟩ := hN₁ n hn_N₁ s hgt
        exact hs ⟨x, hxF, hsx⟩
      · intro u hu_none
        change (if hu : DLim.point u ∈ F then
          some ((hbij_x ⟨DLim.point u, hu⟩).symm ⟨u, rfl⟩).val else none) = none at hu_none
        split_ifs at hu_none with hu
        by_contra hgt
        push Not at hgt
        have hmem : DLim.point u ∈ F :=
          hfinF.mem_toFinset.mpr ⟨DLim.point_mem_supp u, by linarith [hε_pos m]⟩
        exact hu hmem
    have htot := (hE m n hmn).trans hmn_match
    have heq_eps : ε m + 2 * ε m = 3 * ε m := by ring
    rwa [heq_eps] at htot
  refine ⟨DLim, fun k ↦ ?_⟩
  refine isBottleneckMatched_of_tendsto_seq (D k) DLim (hδ_nonneg k) (δ := fun m ↦ δ k + 3 * ε m)
    ?_ fun m ↦ ?_
  · rw [tendsto_order]
    refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun m ↦ ?_, fun b hb ↦ ?_⟩
    · have hpos := hε_pos m
      linarith
    · filter_upwards [(tendsto_order.mp hε_lim).right ((b - δ k) / 3) (by linarith)] with m hm
      linarith
  · have hkm : k ≤ φ (k + m) := (Nat.le_add_right k m).trans (hφ_mono.id_le (k + m))
    have hle : 3 * ε (k + m) ≤ 3 * ε m := by
      have hpow : (1 / 2 : ℝ) ^ (k + m + 2) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      change 3 * (1 / 2 : ℝ) ^ (k + m + 2) ≤ 3 * (1 / 2 : ℝ) ^ (m + 2)
      linarith
    exact (hD k (φ (k + m)) hkm).trans ((hEm_match (k + m)).mono hle)

end AlgebraicTopology
