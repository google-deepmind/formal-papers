module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.GleasonSmoothing

/-!
# Gleason Subadditive Norm and Bilinear Commutator Contraction

From the variable-size Gleason escape-time lemma (`GleasonSmoothing.lean`), this module constructs
the subadditive Gleason norm `Group.gleasonNorm`, establishes its two-sided comparability with
`Group.escapeNorm` and conjugation bounds on compact sets, and proves **Gleason's bilinear
commutator contraction** `‖[g, h]‖_* ≤ C ‖g‖_* ‖h‖_*` via a single self-convolved Gleason bump
function `Ψ = f * f` and the operator commutator identity.

## Main declarations

* `Group.gleasonNorm`: subadditive envelope of `escapeNorm` over finite factorizations.
* `Group.gleasonNorm_mul_le`, `Group.gleasonNorm_inv`, `Group.gleasonNorm_pow_le`,
  `Group.gleasonNorm_zpow_le`, `Group.gleasonNorm_list_prod_le`: metric-norm laws.
* `Group.escapeNorm_le_mul_gleasonNorm`, `Group.exists_gleasonNorm_conj_le`: comparability with
  `escapeNorm` and uniform conjugation bounds on compact subsets.
* `Group.gleasonBump`: single `gleasonNorm`-Lipschitz bump function.
* `Group.exists_gleasonNorm_commutator_le`: **Gleason's Bilinear Commutator Contraction** on
  compact symmetric identity neighborhoods `U₀` with no nontrivial subgroup in `U₀ ^ 4`.
* `Group.exists_gleasonNorm_data`: bundled NSS Gleason norm package for local Lie theory.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Pointwise Topology

namespace Group

/-! ### Subadditive Gleason Norm -/

section GleasonNorm

variable {G : Type*} [Group G]

/-- Subadditive Gleason norm associated to a subset `U₀ ⊆ G`: the infimum of
`∑_{a ∈ L} escapeNorm U₀ a` over all finite factorizations `L.prod = g`. -/
noncomputable def gleasonNorm (U₀ : Set G) (g : G) : ℝ :=
  sInf {r : ℝ | ∃ L : List G, L.prod = g ∧ r = (L.map (escapeNorm U₀)).sum}

theorem gleasonNorm_set_nonempty (U₀ : Set G) (g : G) :
    {r : ℝ | ∃ L : List G, L.prod = g ∧ r = (L.map (escapeNorm U₀)).sum}.Nonempty :=
  ⟨escapeNorm U₀ g, [g], by simp, by simp⟩

theorem gleasonNorm_set_bddBelow (U₀ : Set G) (g : G) :
    BddBelow {r : ℝ | ∃ L : List G, L.prod = g ∧ r = (L.map (escapeNorm U₀)).sum} := by
  refine ⟨0, ?_⟩
  rintro r ⟨L, -, rfl⟩
  exact List.sum_nonneg fun z hz ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
    exact escapeNorm_nonneg U₀ a

theorem gleasonNorm_nonneg (U₀ : Set G) (g : G) : 0 ≤ gleasonNorm U₀ g := by
  refine le_csInf (gleasonNorm_set_nonempty U₀ g) ?_
  rintro _ ⟨L, -, rfl⟩
  exact List.sum_nonneg fun z hz ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
    exact escapeNorm_nonneg U₀ a

theorem gleasonNorm_le_list_sum (U₀ : Set G) (L : List G) :
    gleasonNorm U₀ L.prod ≤ (L.map (escapeNorm U₀)).sum :=
  csInf_le (gleasonNorm_set_bddBelow U₀ L.prod) ⟨L, rfl, rfl⟩

theorem gleasonNorm_le_escapeNorm (U₀ : Set G) (g : G) :
    gleasonNorm U₀ g ≤ escapeNorm U₀ g := by
  have h := gleasonNorm_le_list_sum U₀ [g]
  simpa using h

theorem gleasonNorm_le_one {U₀ : Set G} (h1U₀ : (1 : G) ∈ U₀) (g : G) : gleasonNorm U₀ g ≤ 1 :=
  le_trans (gleasonNorm_le_escapeNorm U₀ g) (escapeNorm_le_one h1U₀ g)

theorem gleasonNorm_one (U₀ : Set G) : gleasonNorm U₀ 1 = 0 := by
  apply le_antisymm
  · have h := gleasonNorm_le_list_sum U₀ []
    simpa using h
  · exact gleasonNorm_nonneg U₀ 1

/-- Exact triangle inequality for `gleasonNorm`. -/
theorem gleasonNorm_mul_le (U₀ : Set G) (g h : G) :
    gleasonNorm U₀ (g * h) ≤ gleasonNorm U₀ g + gleasonNorm U₀ h := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r₁, ⟨L₁, hL₁p, rfl⟩, hr₁⟩ :=
    (csInf_lt_iff (gleasonNorm_set_bddBelow U₀ g) (gleasonNorm_set_nonempty U₀ g)).mp
      (show gleasonNorm U₀ g < gleasonNorm U₀ g + ε / 2 by linarith)
  obtain ⟨r₂, ⟨L₂, hL₂p, rfl⟩, hr₂⟩ :=
    (csInf_lt_iff (gleasonNorm_set_bddBelow U₀ h) (gleasonNorm_set_nonempty U₀ h)).mp
      (show gleasonNorm U₀ h < gleasonNorm U₀ h + ε / 2 by linarith)
  have hle : gleasonNorm U₀ (g * h) ≤ ((L₁ ++ L₂).map (escapeNorm U₀)).sum := by
    have h := gleasonNorm_le_list_sum U₀ (L₁ ++ L₂)
    rwa [List.prod_append, hL₁p, hL₂p] at h
  rw [List.map_append, List.sum_append] at hle
  linarith

theorem gleasonNorm_inv {U₀ : Set G} (hU₀inv : U₀⁻¹ = U₀) (g : G) :
    gleasonNorm U₀ g⁻¹ = gleasonNorm U₀ g := by
  have hrev_prod : ∀ L : List G, (L.reverse.map Inv.inv).prod = L.prod⁻¹ := fun L ↦ by
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, ih]
  have hrev_sum : ∀ L : List G,
      ((L.reverse.map Inv.inv).map (escapeNorm U₀)).sum = (L.map (escapeNorm U₀)).sum := fun L ↦ by
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.reverse_cons, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, escapeNorm_inv hU₀inv, ih, add_comm]
  have hle : ∀ x : G, gleasonNorm U₀ x⁻¹ ≤ gleasonNorm U₀ x := fun x ↦ by
    refine le_csInf (gleasonNorm_set_nonempty U₀ x) ?_
    rintro r ⟨L, hLp, rfl⟩
    let L' : List G := L.reverse.map Inv.inv
    have hL'p : L'.prod = x⁻¹ := by
      dsimp [L']
      rw [hrev_prod L, hLp]
    calc gleasonNorm U₀ x⁻¹ ≤ (L'.map (escapeNorm U₀)).sum := by
            have h := gleasonNorm_le_list_sum U₀ L'
            rwa [hL'p] at h
      _ = (L.map (escapeNorm U₀)).sum := hrev_sum L
  exact le_antisymm (hle g) (by simpa using hle g⁻¹)

theorem gleasonNorm_pow_le (U₀ : Set G) (g : G) (k : ℕ) :
    gleasonNorm U₀ (g ^ k) ≤ (k : ℝ) * gleasonNorm U₀ g := by
  induction k with
  | zero => simp [gleasonNorm_one]
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact le_trans (gleasonNorm_mul_le U₀ (g ^ k) g) (add_le_add ih le_rfl)

theorem gleasonNorm_zpow_le {U₀ : Set G} (hU₀inv : U₀⁻¹ = U₀) (g : G) (k : ℤ) :
    gleasonNorm U₀ (g ^ k) ≤ |(k : ℝ)| * gleasonNorm U₀ g := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simp only [zpow_natCast, Int.cast_natCast, Nat.abs_cast]
    exact gleasonNorm_pow_le U₀ g n
  · simp only [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    rw [gleasonNorm_inv hU₀inv]
    exact gleasonNorm_pow_le U₀ g n

theorem gleasonNorm_list_prod_le (U₀ : Set G) (L : List G) :
    gleasonNorm U₀ L.prod ≤ (L.map (gleasonNorm U₀)).sum := by
  induction L with
  | nil => simp [gleasonNorm_one]
  | cons a t ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact le_trans (gleasonNorm_mul_le U₀ a t.prod) (add_le_add le_rfl ih)

/-- If the variable-size escape bound holds with threshold `δ`, then `gleasonNorm U₀ g < δ`
implies `g ∈ U₀`. -/
theorem mem_of_gleasonNorm_lt {U₀ : Set G} {δ : ℝ}
    (hδ : ∀ L : List G, (L.map (escapeNorm U₀)).sum < δ → L.prod ∈ U₀)
    {g : G} (hg : gleasonNorm U₀ g < δ) : g ∈ U₀ := by
  obtain ⟨r, ⟨L, hLp, rfl⟩, hr⟩ :=
    (csInf_lt_iff (gleasonNorm_set_bddBelow U₀ g) (gleasonNorm_set_nonempty U₀ g)).mp hg
  exact hLp ▸ hδ L hr

/-- **Two-sided comparability**: under the variable-size escape bound with threshold `δ > 0`,
`escapeNorm U₀ g ≤ (2 / δ) * gleasonNorm U₀ g` for all `g : G`. -/
theorem escapeNorm_le_mul_gleasonNorm {U₀ : Set G} (h1U₀ : (1 : G) ∈ U₀) {δ : ℝ} (hδpos : 0 < δ)
    (hδ : ∀ L : List G, (L.map (escapeNorm U₀)).sum < δ → L.prod ∈ U₀) (g : G) :
    escapeNorm U₀ g ≤ (2 / δ) * gleasonNorm U₀ g := by
  rcases eq_or_lt_of_le (gleasonNorm_nonneg U₀ g) with h0 | hpos
  · have hz : gleasonNorm U₀ g = 0 := h0.symm
    have hpow : ∀ j : ℕ, g ^ j ∈ U₀ := fun j ↦ by
      refine mem_of_gleasonNorm_lt hδ ?_
      calc gleasonNorm U₀ (g ^ j) ≤ (j : ℝ) * gleasonNorm U₀ g := gleasonNorm_pow_le U₀ g j
        _ = 0 := by rw [hz, mul_zero]
        _ < δ := hδpos
    rw [(escapeNorm_eq_zero_iff h1U₀ g).mpr hpow, hz, mul_zero]
  · by_cases hbig : δ / 2 ≤ gleasonNorm U₀ g
    · have h1 : (1 : ℝ) ≤ (2 / δ) * gleasonNorm U₀ g := by
        have := mul_le_mul_of_nonneg_left hbig (by positivity : (0 : ℝ) ≤ 2 / δ)
        have hcancel : (2 / δ) * (δ / 2) = 1 := by field_simp [ne_of_gt hδpos]
        linarith
      exact le_trans (escapeNorm_le_one h1U₀ g) h1
    · push Not at hbig
      let r : ℝ := gleasonNorm U₀ g
      have hrpos : 0 < r := hpos
      let M : ℕ := Nat.floor (δ / (2 * r))
      have hMge1 : 1 ≤ M := by
        have hgt : (1 : ℝ) < δ / (2 * r) := (one_lt_div (by positivity)).mpr (by linarith)
        exact Nat.le_floor (by simpa using le_of_lt hgt)
      have hMle : (M : ℝ) * r ≤ δ / 2 := by
        have hfl : (M : ℝ) ≤ δ / (2 * r) := Nat.floor_le (by positivity)
        have := (le_div_iff₀ (by positivity : 0 < 2 * r)).mp hfl
        linarith
      have hmem : ∀ j : ℕ, j < M + 1 → g ^ j ∈ U₀ := fun j hj ↦ by
        refine mem_of_gleasonNorm_lt hδ ?_
        have hjle : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hj
        calc gleasonNorm U₀ (g ^ j) ≤ (j : ℝ) * r := gleasonNorm_pow_le U₀ g j
          _ ≤ (M : ℝ) * r := mul_le_mul_of_nonneg_right hjle (le_of_lt hrpos)
          _ ≤ δ / 2 := hMle
          _ < δ := by linarith
      have hle := escapeNorm_le_inv_of_forall_lt (Nat.succ_pos M) hmem
      have hM1gt : δ / (2 * r) < ((M + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (δ / (2 * r))
      have hinv : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ (2 / δ) * r := by
        have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hM1pos]
        have h1 : δ < ((M + 1 : ℕ) : ℝ) * (2 * r) := (div_lt_iff₀ (by positivity)).mp hM1gt
        have h2 : δ / δ < (((M + 1 : ℕ) : ℝ) * (2 * r)) / δ :=
          (div_lt_div_iff_of_pos_right hδpos).mpr h1
        rw [div_self (ne_of_gt hδpos)] at h2
        linarith [show (2 / δ) * r * ((M + 1 : ℕ) : ℝ) =
          (((M + 1 : ℕ) : ℝ) * (2 * r)) / δ by ring]
      exact le_trans hle hinv

theorem gleasonNorm_eq_zero_iff {U₀ : Set G} (h1U₀ : (1 : G) ∈ U₀) (hU₀inv : U₀⁻¹ = U₀)
    (hnss : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ → H = ⊥) {δ : ℝ} (hδpos : 0 < δ)
    (hδ : ∀ L : List G, (L.map (escapeNorm U₀)).sum < δ → L.prod ∈ U₀) (g : G) :
    gleasonNorm U₀ g = 0 ↔ g = 1 := by
  constructor
  · intro h0
    have hesc0 : escapeNorm U₀ g = 0 := le_antisymm
      (by simpa [h0] using escapeNorm_le_mul_gleasonNorm h1U₀ hδpos hδ g)
      (escapeNorm_nonneg U₀ g)
    have hsub : (Subgroup.zpowers g : Set G) ⊆ U₀ := by
      rintro _ ⟨k, rfl⟩
      exact (escapeNorm_eq_zero_iff_zpow h1U₀ hU₀inv g).mp hesc0 k
    exact Subgroup.mem_bot.mp (hnss (Subgroup.zpowers g) hsub ▸ Subgroup.mem_zpowers g)
  · rintro rfl; exact gleasonNorm_one U₀

theorem abs_gleasonNorm_sub_le {U₀ : Set G} (hU₀inv : U₀⁻¹ = U₀) (x y : G) :
    |gleasonNorm U₀ x - gleasonNorm U₀ y| ≤ gleasonNorm U₀ (y⁻¹ * x) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := gleasonNorm_mul_le U₀ y (y⁻¹ * x)
    rw [mul_inv_cancel_left] at h
    linarith
  · have h := gleasonNorm_mul_le U₀ x (x⁻¹ * y)
    rw [mul_inv_cancel_left] at h
    have hinv : gleasonNorm U₀ (x⁻¹ * y) = gleasonNorm U₀ (y⁻¹ * x) := by
      rw [← gleasonNorm_inv hU₀inv (y⁻¹ * x), mul_inv_rev, inv_inv]
    linarith

/-- Continuity of `gleasonNorm U₀` on a topological group when `U₀ ∈ 𝓝 1` is symmetric. -/
theorem tendsto_gleasonNorm_nhds_one [TopologicalSpace G] [IsTopologicalGroup G]
    {U₀ : Set G} (hU₀ : U₀ ∈ 𝓝 (1 : G)) :
    Tendsto (gleasonNorm U₀) (𝓝 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp (tendsto_escapeNorm_nhds_one hU₀)) ε hε
  refine hev.mono fun g hg ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg U₀ g)]
  have hlt : escapeNorm U₀ g < ε := by
    have : |escapeNorm U₀ g| < ε := by simpa [Real.dist_eq] using hg
    rwa [abs_of_nonneg (escapeNorm_nonneg U₀ g)] at this
  exact lt_of_le_of_lt (gleasonNorm_le_escapeNorm U₀ g) hlt

theorem continuous_gleasonNorm [TopologicalSpace G] [IsTopologicalGroup G]
    {U₀ : Set G} (hU₀ : U₀ ∈ 𝓝 (1 : G)) (hU₀inv : U₀⁻¹ = U₀) :
    Continuous (gleasonNorm U₀) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : {z : G | dist (gleasonNorm U₀ z) 0 < ε} ∈ 𝓝 (1 : G) :=
    (Metric.tendsto_nhds.mp (tendsto_gleasonNorm_nhds_one hU₀)) ε hε
  have hpre : (fun x : G ↦ y⁻¹ * x) ⁻¹' {z : G | dist (gleasonNorm U₀ z) 0 < ε} ∈ 𝓝 y :=
    (continuous_const_mul y⁻¹).continuousAt.preimage_mem_nhds (by rw [inv_mul_cancel]; exact h1)
  refine Filter.mem_of_superset hpre fun x hx ↦ ?_
  change dist (gleasonNorm U₀ x) (gleasonNorm U₀ y) < ε
  rw [Real.dist_eq]
  have hlt : gleasonNorm U₀ (y⁻¹ * x) < ε := by
    have : |gleasonNorm U₀ (y⁻¹ * x)| < ε := by simpa [Real.dist_eq] using hx
    rwa [abs_of_nonneg (gleasonNorm_nonneg U₀ _)] at this
  exact lt_of_le_of_lt (abs_gleasonNorm_sub_le hU₀inv x y) hlt

theorem exists_gleasonNorm_lt_imp_mem [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {U₀ : Set G} (hU₀c : IsCompact U₀) (h1U₀ : (1 : G) ∈ U₀) (hU₀inv : U₀⁻¹ = U₀)
    (hnss : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ → H = ⊥) {δ : ℝ} (hδpos : 0 < δ)
    (hδ : ∀ L : List G, (L.map (escapeNorm U₀)).sum < δ → L.prod ∈ U₀)
    {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : G, gleasonNorm U₀ g < r → g ∈ V := by
  obtain ⟨η, hηpos, hη⟩ := exists_escapeNorm_lt_imp_mem_of_nss hU₀c h1U₀ hU₀inv hnss hV
  refine ⟨η * δ / 2, by positivity, fun g hg ↦ hη g ?_⟩
  calc escapeNorm U₀ g ≤ (2 / δ) * gleasonNorm U₀ g :=
        escapeNorm_le_mul_gleasonNorm h1U₀ hδpos hδ g
    _ < (2 / δ) * (η * δ / 2) := mul_lt_mul_of_pos_left hg (by positivity)
    _ = η := by field_simp [ne_of_gt hδpos]

/-- Uniform conjugation bound for `gleasonNorm` on compact sets. -/
theorem exists_gleasonNorm_conj_le [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {U₀ : Set G} (hU₀c : IsCompact U₀) (hU₀nhds : U₀ ∈ 𝓝 (1 : G)) (hU₀inv : U₀⁻¹ = U₀)
    (hnss : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ → H = ⊥) {δ : ℝ} (hδpos : 0 < δ)
    (hδ : ∀ L : List G, (L.map (escapeNorm U₀)).sum < δ → L.prod ∈ U₀)
    {K : Set G} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k ∈ K, ∀ g : G, gleasonNorm U₀ (k * g * k⁻¹) ≤ C * gleasonNorm U₀ g := by
  have h1U₀ : (1 : G) ∈ U₀ := mem_of_mem_nhds hU₀nhds
  obtain ⟨W, hWo, h1W, -, hKW⟩ := exists_open_symm_nhds_one_conj_subset hK hU₀nhds
  obtain ⟨C₀, hC₀1, hC₀⟩ :=
    exists_escapeNorm_le_mul_of_nss hU₀c h1U₀ hU₀inv hnss (hWo.mem_nhds h1W)
  refine ⟨max 1 (C₀ * (2 / δ)), le_max_left _ _, fun k hk g ↦ ?_⟩
  have hsub : ∀ w ∈ W, k * w * k⁻¹ ∈ U₀ := fun w hw ↦ hKW k hk w hw
  calc gleasonNorm U₀ (k * g * k⁻¹)
      ≤ escapeNorm U₀ (k * g * k⁻¹) := gleasonNorm_le_escapeNorm U₀ _
    _ ≤ escapeNorm W g := escapeNorm_conj_le h1W hsub g
    _ ≤ C₀ * escapeNorm U₀ g := hC₀ g
    _ ≤ C₀ * ((2 / δ) * gleasonNorm U₀ g) :=
        mul_le_mul_of_nonneg_left (escapeNorm_le_mul_gleasonNorm h1U₀ hδpos hδ g) (by linarith)
    _ = (C₀ * (2 / δ)) * gleasonNorm U₀ g := by ring
    _ ≤ max 1 (C₀ * (2 / δ)) * gleasonNorm U₀ g :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (gleasonNorm_nonneg U₀ g)

end GleasonNorm

/-! ### Single `gleasonNorm`-Lipschitz Bump and Bilinear Commutator Contraction -/

section CommutatorContraction

variable {G : Type*} [Group G]

/-- Symmetry of `leftTransNorm` under group inversion. -/
theorem leftTransNorm_inv {F : G → ℝ} {M : ℝ} (hFM : ∀ x, |F x| ≤ M) (a : G) :
    leftTransNorm F a⁻¹ = leftTransNorm F a := by
  have hle : ∀ b : G, leftTransNorm F b⁻¹ ≤ leftTransNorm F b := fun b ↦ by
    refine leftTransNorm_le fun x ↦ ?_
    rw [inv_inv, abs_sub_comm]
    have h := abs_left_translate_sub_le hFM b (b * x)
    rwa [inv_mul_cancel_left] at h
  exact le_antisymm (hle a) (by simpa using hle a⁻¹)

/-- Single `gleasonNorm`-Lipschitz bump function `f(x) = sup_{‖y‖_* < r} (1 - ‖y‖_*/r) φ(y⁻¹ x)`. -/
noncomputable def gleasonBump (U₀ : Set G) (r : ℝ) (φ : G → ℝ) (x : G) : ℝ :=
  sSup {val : ℝ | ∃ y : G, gleasonNorm U₀ y < r ∧
    val = (1 - gleasonNorm U₀ y / r) * φ (y⁻¹ * x)}

theorem gleasonBump_bddAbove {U₀ : Set G} {r : ℝ} (hr : 0 < r) {φ : G → ℝ}
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : G) :
    BddAbove {val : ℝ | ∃ y : G, gleasonNorm U₀ y < r ∧
      val = (1 - gleasonNorm U₀ y / r) * φ (y⁻¹ * x)} := by
  refine ⟨1, ?_⟩
  rintro val ⟨y, -, rfl⟩
  have hfac_le : 1 - gleasonNorm U₀ y / r ≤ 1 := by
    have : 0 ≤ gleasonNorm U₀ y / r := div_nonneg (gleasonNorm_nonneg U₀ y) (le_of_lt hr)
    linarith
  calc (1 - gleasonNorm U₀ y / r) * φ (y⁻¹ * x)
      ≤ 1 * 1 := mul_le_mul hfac_le (hφ01 _).2 (hφ01 _).1 zero_le_one
    _ = 1 := one_mul 1

theorem le_gleasonBump {U₀ : Set G} {r : ℝ} (hr : 0 < r) {φ : G → ℝ}
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : G) :
    φ x ≤ gleasonBump U₀ r φ x := by
  refine le_csSup (gleasonBump_bddAbove hr hφ01 x) ⟨1, by simpa [gleasonNorm_one] using hr, ?_⟩
  simp [gleasonNorm_one]

theorem gleasonBump_nonneg {U₀ : Set G} {r : ℝ} (hr : 0 < r) {φ : G → ℝ}
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : G) :
    0 ≤ gleasonBump U₀ r φ x :=
  le_trans (hφ01 x).1 (le_gleasonBump hr hφ01 x)

theorem gleasonBump_le_one {U₀ : Set G} {r : ℝ} (hr : 0 < r) {φ : G → ℝ}
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : G) :
    gleasonBump U₀ r φ x ≤ 1 := by
  refine csSup_le ⟨φ x, 1, by simpa [gleasonNorm_one] using hr, by simp [gleasonNorm_one]⟩ ?_
  rintro val ⟨y, -, rfl⟩
  have hfac_le : 1 - gleasonNorm U₀ y / r ≤ 1 := by
    have : 0 ≤ gleasonNorm U₀ y / r := div_nonneg (gleasonNorm_nonneg U₀ y) (le_of_lt hr)
    linarith
  calc (1 - gleasonNorm U₀ y / r) * φ (y⁻¹ * x)
      ≤ 1 * 1 := mul_le_mul hfac_le (hφ01 _).2 (hφ01 _).1 zero_le_one
    _ = 1 := one_mul 1

theorem gleasonBump_eq_zero_of_not_mem {U₀ U₁ : Set G} {r : ℝ} (hr : 0 < r) {φ : G → ℝ}
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hrU₀ : ∀ y : G, gleasonNorm U₀ y < r → y ∈ U₀)
    (hφ0 : ∀ z, z ∉ U₁ → φ z = 0) {x : G} (hx : x ∉ U₀ * U₁) :
    gleasonBump U₀ r φ x = 0 := by
  apply le_antisymm
  · refine csSup_le ⟨φ x, 1, by simpa [gleasonNorm_one] using hr, by simp [gleasonNorm_one]⟩ ?_
    rintro val ⟨y, hylt, rfl⟩
    have hyU₀ : y ∈ U₀ := hrU₀ y hylt
    have hnotU₁ : y⁻¹ * x ∉ U₁ := fun hmem ↦ hx ⟨y, hyU₀, y⁻¹ * x, hmem, mul_inv_cancel_left y x⟩
    rw [hφ0 _ hnotU₁, mul_zero]
  · exact gleasonBump_nonneg hr hφ01 x

theorem gleasonBump_right_sub_le {U₀ : Set G} {r : ℝ} (hr : 0 < r) {φ : G → ℝ}
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {g : G} {ε : ℝ} (hε : 0 ≤ ε)
    (hφg : ∀ z : G, |φ (z * g) - φ z| ≤ ε) (x : G) :
    |gleasonBump U₀ r φ (x * g) - gleasonBump U₀ r φ x| ≤ ε := by
  have hdir : ∀ (y h : G), (∀ z : G, φ (z * h) ≤ φ z + ε) →
      gleasonBump U₀ r φ (y * h) ≤ gleasonBump U₀ r φ y + ε := fun y h hφh ↦ by
    refine csSup_le ⟨φ (y * h), 1, by simpa [gleasonNorm_one] using hr,
      by simp [gleasonNorm_one]⟩ ?_
    rintro val ⟨u, hult, rfl⟩
    have hfac_le : 1 - gleasonNorm U₀ u / r ≤ 1 := by
      have : 0 ≤ gleasonNorm U₀ u / r := div_nonneg (gleasonNorm_nonneg U₀ u) (le_of_lt hr)
      linarith
    have hfac_nn : 0 ≤ 1 - gleasonNorm U₀ u / r := by
      have : gleasonNorm U₀ u / r < 1 := (div_lt_one hr).mpr hult
      linarith
    have hmem : (1 - gleasonNorm U₀ u / r) * φ (u⁻¹ * y) ≤ gleasonBump U₀ r φ y :=
      le_csSup (gleasonBump_bddAbove hr hφ01 y) ⟨u, hult, rfl⟩
    rw [← mul_assoc]
    calc (1 - gleasonNorm U₀ u / r) * φ (u⁻¹ * y * h)
        ≤ (1 - gleasonNorm U₀ u / r) * (φ (u⁻¹ * y) + ε) :=
          mul_le_mul_of_nonneg_left (hφh (u⁻¹ * y)) hfac_nn
      _ = (1 - gleasonNorm U₀ u / r) * φ (u⁻¹ * y) + (1 - gleasonNorm U₀ u / r) * ε := by ring
      _ ≤ gleasonBump U₀ r φ y + 1 * ε := by gcongr
      _ = gleasonBump U₀ r φ y + ε := by ring
  rw [abs_sub_le_iff]
  constructor
  · linarith [hdir x g fun z ↦ by linarith [(abs_sub_le_iff.mp (hφg z)).1]]
  · have h2 := hdir (x * g) g⁻¹ fun z ↦ by
      have h := (abs_sub_le_iff.mp (hφg (z * g⁻¹))).2
      rw [inv_mul_cancel_right] at h
      linarith
    rw [mul_inv_cancel_right] at h2
    linarith

theorem continuous_gleasonBump [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] {U₀ K : Set G} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    {φ : G → ℝ} (hφc : Continuous φ) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφ0 : ∀ x, x ∉ K → φ x = 0) :
    Continuous (gleasonBump U₀ r φ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W, hW, hWbd⟩ := exists_nhds_one_right_unif_cont hK hφc hφ0 (ε := ε / 2) (by linarith)
  have hpre : (fun x : G ↦ x₀⁻¹ * x) ⁻¹' W ∈ 𝓝 x₀ :=
    (continuous_const_mul x₀⁻¹).continuousAt.preimage_mem_nhds (by simpa using hW)
  refine Filter.mem_of_superset hpre fun x hx ↦ ?_
  change dist (gleasonBump U₀ r φ x) (gleasonBump U₀ r φ x₀) < ε
  rw [Real.dist_eq]
  have hle := gleasonBump_right_sub_le (U₀ := U₀) hr hφ01 (by linarith)
    (fun z ↦ le_of_lt (hWbd z (x₀⁻¹ * x) hx)) x₀
  rw [mul_inv_cancel_left] at hle
  linarith

/-- Global `gleasonNorm`-Lipschitz property of `gleasonBump`. -/
theorem gleasonBump_left_lipschitz {U₀ : Set G} (hU₀inv : U₀⁻¹ = U₀) {r : ℝ} (hr : 0 < r)
    {φ : G → ℝ} (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (g x : G) :
    |gleasonBump U₀ r φ (g⁻¹ * x) - gleasonBump U₀ r φ x| ≤ gleasonNorm U₀ g / r := by
  have hdir : ∀ (a y : G),
      gleasonBump U₀ r φ (a⁻¹ * y) ≤ gleasonBump U₀ r φ y + gleasonNorm U₀ a / r := fun a y ↦ by
    refine csSup_le ⟨φ (a⁻¹ * y), 1, by simpa [gleasonNorm_one] using hr,
      by simp [gleasonNorm_one]⟩ ?_
    rintro val ⟨u, hult, rfl⟩
    by_cases hlt : gleasonNorm U₀ a + gleasonNorm U₀ u < r
    · have haum : gleasonNorm U₀ (a * u) < r :=
        lt_of_le_of_lt (gleasonNorm_mul_le U₀ a u) hlt
      have hmem : (1 - gleasonNorm U₀ (a * u) / r) * φ ((a * u)⁻¹ * y) ≤ gleasonBump U₀ r φ y :=
        le_csSup (gleasonBump_bddAbove hr hφ01 y) ⟨a * u, haum, rfl⟩
      rw [mul_inv_rev, mul_assoc] at hmem
      have htri : gleasonNorm U₀ (a * u) / r ≤ (gleasonNorm U₀ a + gleasonNorm U₀ u) / r :=
        div_le_div_of_nonneg_right (gleasonNorm_mul_le U₀ a u) (le_of_lt hr)
      have hfac_le : 1 - (gleasonNorm U₀ a + gleasonNorm U₀ u) / r ≤
          1 - gleasonNorm U₀ (a * u) / r := by linarith
      have hstep : (1 - (gleasonNorm U₀ a + gleasonNorm U₀ u) / r) * φ (u⁻¹ * (a⁻¹ * y)) ≤
          gleasonBump U₀ r φ y :=
        le_trans (mul_le_mul_of_nonneg_right hfac_le (hφ01 _).1) hmem
      have hsplit : (1 - gleasonNorm U₀ u / r) * φ (u⁻¹ * (a⁻¹ * y)) =
          (1 - (gleasonNorm U₀ a + gleasonNorm U₀ u) / r) * φ (u⁻¹ * (a⁻¹ * y)) +
            (gleasonNorm U₀ a / r) * φ (u⁻¹ * (a⁻¹ * y)) := by ring
      rw [hsplit]
      have hmul : (gleasonNorm U₀ a / r) * φ (u⁻¹ * (a⁻¹ * y)) ≤ gleasonNorm U₀ a / r := by
        calc (gleasonNorm U₀ a / r) * φ (u⁻¹ * (a⁻¹ * y))
            ≤ (gleasonNorm U₀ a / r) * 1 :=
              mul_le_mul_of_nonneg_left (hφ01 _).2
                (div_nonneg (gleasonNorm_nonneg U₀ a) (le_of_lt hr))
          _ = gleasonNorm U₀ a / r := mul_one _
      linarith
    · push Not at hlt
      have hfac_le : 1 - gleasonNorm U₀ u / r ≤ gleasonNorm U₀ a / r := by
        have h1 : r / r ≤ (gleasonNorm U₀ a + gleasonNorm U₀ u) / r :=
          div_le_div_of_nonneg_right hlt (le_of_lt hr)
        rw [div_self (ne_of_gt hr), add_div] at h1
        linarith
      have hle1 : (1 - gleasonNorm U₀ u / r) * φ (u⁻¹ * (a⁻¹ * y)) ≤ gleasonNorm U₀ a / r := by
        calc (1 - gleasonNorm U₀ u / r) * φ (u⁻¹ * (a⁻¹ * y))
            ≤ (gleasonNorm U₀ a / r) * 1 :=
              mul_le_mul hfac_le (hφ01 _).2 (hφ01 _).1
                (div_nonneg (gleasonNorm_nonneg U₀ a) (le_of_lt hr))
          _ = gleasonNorm U₀ a / r := mul_one _
      linarith [gleasonBump_nonneg (U₀ := U₀) hr hφ01 y]
  rw [abs_sub_le_iff]
  constructor
  · linarith [hdir g x]
  · have h2 := hdir g⁻¹ (g⁻¹ * x)
    rw [inv_inv, mul_inv_cancel_left, gleasonNorm_inv hU₀inv] at h2
    linarith

/-- Helper: if `0 < escapeNorm U₀ c` and `1 ∈ U₀`, then `c` has an exact escape time `N ≥ 1`
with `escapeNorm U₀ c = 1 / N`, `c ^ N ∉ U₀`, and `c ^ (N - 1) ∈ U₀`. -/
theorem exists_escapeTime_of_escapeNorm_pos {U₀ : Set G} (h1U₀ : (1 : G) ∈ U₀) {c : G}
    (hpos : 0 < escapeNorm U₀ c) :
    ∃ N : ℕ, 1 ≤ N ∧ escapeNorm U₀ c = (1 : ℝ) / (N : ℝ) ∧ c ^ N ∉ U₀ ∧ c ^ (N - 1) ∈ U₀ := by
  classical
  have hex : ∃ n : ℕ, c ^ n ∉ U₀ := by
    by_contra hall
    push Not at hall
    exact ne_of_gt hpos ((escapeNorm_eq_zero_iff h1U₀ c).mpr hall)
  let N : ℕ := Nat.find hex
  have hNnot : c ^ N ∉ U₀ := Nat.find_spec hex
  have hNge1 : 1 ≤ N := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, pow_zero] at hNnot
    exact hNnot h1U₀)
  have hNprev : c ^ (N - 1) ∈ U₀ := by
    by_contra hnot
    exact Nat.find_min hex (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hNge1) Nat.zero_lt_one)
      hnot
  have hNpos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hNge1
  have heq : escapeNorm U₀ c = (1 : ℝ) / (N : ℝ) := by
    apply le_antisymm
    · refine escapeNorm_le_inv_of_forall_lt hNpos fun j hj ↦ ?_
      by_contra hnot
      exact Nat.find_min hex hj hnot
    · by_contra hlt
      exact hNnot (pow_mem_of_escapeNorm_lt h1U₀ hNpos (lt_of_not_ge hlt) N le_rfl)
  exact ⟨N, hNge1, heq, hNnot, hNprev⟩

/-- **Gleason's Bilinear Commutator Contraction**: if `U₀` is a compact symmetric identity
neighborhood in a locally compact Hausdorff topological group `G` such that `U₀ ^ 4` contains no
nontrivial subgroup of `G`, and `hδ` is the variable-size escape bound on `U₀`, then there exists
`C > 0` such that `gleasonNorm U₀ (g * h * g⁻¹ * h⁻¹) ≤ C * gleasonNorm U₀ g * gleasonNorm U₀ h`
for all `g, h ∈ U₀`. -/
theorem exists_gleasonNorm_commutator_le [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    {U₀ : Set G} (hU₀c : IsCompact U₀) (hU₀nhds : U₀ ∈ 𝓝 (1 : G)) (hU₀inv : U₀⁻¹ = U₀)
    (hnss4 : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ ^ 4 → H = ⊥) {δ : ℝ} (hδpos : 0 < δ)
    (hδ : ∀ L : List G, (L.map (escapeNorm U₀)).sum < δ → L.prod ∈ U₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ U₀, ∀ h ∈ U₀,
      gleasonNorm U₀ (g * h * g⁻¹ * h⁻¹) ≤ C * gleasonNorm U₀ g * gleasonNorm U₀ h := by
  classical
  have h1U₀ : (1 : G) ∈ U₀ := mem_of_mem_nhds hU₀nhds
  have hU₀sub4 : U₀ ⊆ U₀ ^ 4 := fun x hx ↦ by
    rw [pow_succ, pow_succ, pow_succ, pow_one]
    exact ⟨x * 1 * 1, ⟨x * 1, ⟨x, hx, 1, h1U₀, rfl⟩, 1, h1U₀, rfl⟩, 1, h1U₀, by simp⟩
  have hnss1 : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ → H = ⊥ := fun H hH ↦
    hnss4 H (hH.trans hU₀sub4)
  let S_ring : Set G := (U₀ * U₀) \ interior U₀
  by_cases hring_empty : S_ring = ∅
  · -- Discrete degenerate case: `U₀ * U₀ ⊆ U₀`, so `U₀ = {1}`.
    have hU₀mul : ∀ a ∈ U₀, ∀ b ∈ U₀, a * b ∈ U₀ := fun a ha b hb ↦ by
      by_contra hnot
      have hmem : a * b ∈ S_ring := ⟨⟨a, ha, b, hb, rfl⟩, fun hi ↦ hnot (interior_subset hi)⟩
      rw [hring_empty] at hmem
      exact hmem
    let H₀ : Subgroup G :=
      { carrier := U₀
        one_mem' := h1U₀
        mul_mem' := fun ha hb ↦ hU₀mul _ ha _ hb
        inv_mem' := fun ha ↦ by rw [← hU₀inv]; exact Set.inv_mem_inv.mpr ha }
    have hH₀bot : H₀ = ⊥ := hnss1 H₀ (fun _ hx ↦ hx)
    refine ⟨1, zero_lt_one, fun g hg h hh ↦ ?_⟩
    have hg1 : g = 1 := Subgroup.mem_bot.mp (hH₀bot ▸ hg)
    have hh1 : h = 1 := Subgroup.mem_bot.mp (hH₀bot ▸ hh)
    subst hg1; subst hh1
    simp [gleasonNorm_one]
  · -- Main case: `S_ring` is nonempty compact; construct `Ψ = rightConv μ f f`.
    let _ : MeasurableSpace G := borel G
    have _ : BorelSpace G := ⟨rfl⟩
    let μ : Measure G := Measure.haar
    obtain ⟨U₁, hU₁c, hU₁nhds, hU₁inv, hU₁sub⟩ := exists_compact_symm_nhds_one_subset hU₀nhds
    obtain ⟨Kφ, φ, hKφc, hKφsub, hφc, hφ01, hφ1, hφ0⟩ := exists_continuous_bump_nhds_one hU₁nhds
    have hφ0_U₁ : ∀ x, x ∉ U₁ → φ x = 0 := fun x hx ↦ hφ0 x fun hmem ↦ hx (hKφsub hmem)
    let r : ℝ := δ / 2
    have hrpos : 0 < r := by positivity
    let f : G → ℝ := gleasonBump U₀ r φ
    let Kf : Set G := U₀ * U₁
    have hKfc : IsCompact Kf := hU₀c.mul hU₁c
    have hf_cont : Continuous f := continuous_gleasonBump hKφc hrpos hφc hφ01 hφ0
    have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ gleasonBump_nonneg hrpos hφ01 x
    have hf_le1 : ∀ x, f x ≤ 1 := fun x ↦ gleasonBump_le_one hrpos hφ01 x
    have hf_bdd : ∀ x, |f x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hf_nn x)]; exact hf_le1 x
    have hf_supp : ∀ x, x ∉ Kf → f x = 0 := fun x hx ↦
      gleasonBump_eq_zero_of_not_mem hrpos hφ01
        (fun y hy ↦ mem_of_gleasonNorm_lt hδ (lt_trans hy (by dsimp [r]; linarith))) hφ0_U₁ hx
    have hf1_pos : 0 < f 1 := lt_of_lt_of_le (by linarith) (le_gleasonBump hrpos hφ01 1)
    let Ψ : G → ℝ := rightConv μ f f
    let KΨ : Set G := Kf * Kf
    have hKΨc : IsCompact KΨ := hKfc.mul hKfc
    have hΨ_cont : Continuous Ψ :=
      continuous_rightConv μ hKfc hKfc hf_cont hf_cont hf_supp hf_supp zero_le_one hf_bdd
    have hΨ_bdd : ∀ x, |Ψ x| ≤ (μ Kf).toReal := fun x ↦ by
      simpa using abs_rightConv_le μ hKfc hf_cont hf_cont hf_supp zero_le_one
        hf_bdd hf_bdd x
    have hΨ_supp : ∀ x, x ∉ KΨ → Ψ x = 0 := fun x hx ↦
      rightConv_eq_zero_of_not_mem μ hf_supp hf_supp hx
    have hΨ1_pos : 0 < Ψ 1 :=
      rightConv_pos_at_one μ hKfc hf_cont hf_cont hf_supp hf_nn hf_nn hf1_pos hf1_pos
    have hstab_sub4 : (leftStabilizer Ψ : Set G) ⊆ U₀ ^ 4 := by
      have hinv := leftStabilizer_subset_inv (ne_of_gt hΨ1_pos) hΨ_supp
      refine hinv.trans ?_
      rintro g hg
      obtain ⟨z₁, ⟨u₁, hu₁, v₁, hv₁, rfl⟩, z₂, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, hge⟩ := Set.mem_inv.mp hg
      have hg_eq : g = v₂⁻¹ * u₂⁻¹ * v₁⁻¹ * u₁⁻¹ := by
        have h := congrArg Inv.inv hge
        simpa [mul_inv_rev, mul_assoc] using h.symm
      rw [hg_eq, pow_succ, pow_succ, pow_succ, pow_one]
      have hv₂' : v₂⁻¹ ∈ U₀ := hU₁sub (by rw [← hU₁inv]; exact Set.inv_mem_inv.mpr hv₂)
      have hu₂' : u₂⁻¹ ∈ U₀ := by rw [← hU₀inv]; exact Set.inv_mem_inv.mpr hu₂
      have hv₁' : v₁⁻¹ ∈ U₀ := hU₁sub (by rw [← hU₁inv]; exact Set.inv_mem_inv.mpr hv₁)
      have hu₁' : u₁⁻¹ ∈ U₀ := by rw [← hU₀inv]; exact Set.inv_mem_inv.mpr hu₁
      exact ⟨v₂⁻¹ * u₂⁻¹ * v₁⁻¹, ⟨v₂⁻¹ * u₂⁻¹, ⟨v₂⁻¹, hv₂', u₂⁻¹, hu₂', rfl⟩, v₁⁻¹, hv₁', rfl⟩,
        u₁⁻¹, hu₁', rfl⟩
    have hstab_bot : leftStabilizer Ψ = ⊥ := hnss4 (leftStabilizer Ψ) hstab_sub4
    -- Fixed compact support `K := U₀ * Kf` for left-translates by elements of `U₀`.
    let K : Set G := U₀ * Kf
    have hKc : IsCompact K := hU₀c.mul hKfc
    have hΨ_lip_U₀ : ∀ g ∈ U₀, leftTransNorm Ψ g ≤ ((μ K).toReal / r) * gleasonNorm U₀ g :=
      fun g hg ↦ by
        refine leftTransNorm_le fun x ↦ ?_
        have hshift_cont : Continuous (fun y ↦ f (g⁻¹ * y)) :=
          hf_cont.comp (continuous_const_mul _)
        have hshift_supp : ∀ y, y ∉ K → f (g⁻¹ * y) = 0 := fun y hy ↦
          hf_supp _ fun hmem ↦ hy ⟨g, hg, g⁻¹ * y, hmem, mul_inv_cancel_left g y⟩
        have hf_suppK : ∀ y, y ∉ K → f y = 0 := fun y hy ↦
          hf_supp _ fun hmem ↦ hy ⟨1, h1U₀, y, hmem, one_mul y⟩
        have heq : Ψ (g⁻¹ * x) - Ψ x = rightConv μ (fun y ↦ f (g⁻¹ * y) - f y) f x := by
          dsimp only [Ψ]
          rw [rightConv_left_translate, rightConv_sub_left μ hKc hshift_cont hf_cont hf_cont
            hshift_supp hf_suppK]
        rw [heq]
        have hdiff_cont : Continuous (fun y ↦ f (g⁻¹ * y) - f y) := hshift_cont.sub hf_cont
        have hle := abs_rightConv_le μ hKc hdiff_cont hf_cont
          (fun y hy ↦ by rw [hshift_supp y hy, hf_suppK y hy, sub_self])
          (div_nonneg (gleasonNorm_nonneg U₀ g) (le_of_lt hrpos))
          (fun y ↦ gleasonBump_left_lipschitz hU₀inv hrpos hφ01 g y) hf_bdd x
        linarith [show gleasonNorm U₀ g / r * 1 * (μ K).toReal =
          (μ K).toReal / r * gleasonNorm U₀ g by ring]
    have hΨ_norm_cont : Continuous (leftTransNorm Ψ) := by
      rw [continuous_iff_continuousAt]
      intro z₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let C₁ : ℝ := (μ K).toReal / r + 1
      have hC₁pos : 0 < C₁ := by positivity
      have hnhds1 : U₀ ∩ (gleasonNorm U₀) ⁻¹' Metric.ball 0 (ε / C₁) ∈ 𝓝 (1 : G) :=
        Filter.inter_mem hU₀nhds
          ((tendsto_gleasonNorm_nhds_one hU₀nhds).eventually
            (Metric.ball_mem_nhds (0 : ℝ) (by positivity)))
      have hpre : (fun z : G ↦ z₀⁻¹ * z) ⁻¹'
          (U₀ ∩ (gleasonNorm U₀) ⁻¹' Metric.ball 0 (ε / C₁)) ∈ 𝓝 z₀ :=
        (continuous_const_mul z₀⁻¹).continuousAt.preimage_mem_nhds (by simpa using hnhds1)
      refine Filter.mem_of_superset hpre fun z hz ↦ ?_
      change dist (leftTransNorm Ψ z) (leftTransNorm Ψ z₀) < ε
      rw [Real.dist_eq]
      have hdiff : |leftTransNorm Ψ z - leftTransNorm Ψ z₀| ≤ leftTransNorm Ψ (z₀⁻¹ * z) := by
        rw [abs_sub_le_iff]
        constructor
        · have h := leftTransNorm_mul_le hΨ_bdd z₀ (z₀⁻¹ * z)
          rw [mul_inv_cancel_left] at h
          linarith
        · have h := leftTransNorm_mul_le hΨ_bdd z (z⁻¹ * z₀)
          rw [mul_inv_cancel_left] at h
          have hinv : leftTransNorm Ψ (z⁻¹ * z₀) = leftTransNorm Ψ (z₀⁻¹ * z) := by
            rw [← leftTransNorm_inv hΨ_bdd (z₀⁻¹ * z), mul_inv_rev, inv_inv]
          linarith
      have hgnlt : gleasonNorm U₀ (z₀⁻¹ * z) < ε / C₁ := by
        have : |gleasonNorm U₀ (z₀⁻¹ * z)| < ε / C₁ := by simpa [Real.dist_eq] using hz.2
        rwa [abs_of_nonneg (gleasonNorm_nonneg U₀ _)] at this
      calc |leftTransNorm Ψ z - leftTransNorm Ψ z₀|
          ≤ leftTransNorm Ψ (z₀⁻¹ * z) := hdiff
        _ ≤ ((μ K).toReal / r) * gleasonNorm U₀ (z₀⁻¹ * z) := hΨ_lip_U₀ _ hz.1
        _ ≤ C₁ * gleasonNorm U₀ (z₀⁻¹ * z) :=
            mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) (gleasonNorm_nonneg U₀ _)
        _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hgnlt hC₁pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hC₁pos)
    -- Compact lower bound `c_Ψ > 0` on `S_ring = (U₀ * U₀) \ interior U₀`.
    have hring_comp : IsCompact S_ring :=
      (hU₀c.mul hU₀c).inter_right isOpen_interior.isClosed_compl
    have hring_ne : S_ring.Nonempty := Set.ne_empty_iff_nonempty.mp hring_empty
    obtain ⟨z_min, hzmin_mem, hzmin_le⟩ :=
      hring_comp.exists_isMinOn hring_ne hΨ_norm_cont.continuousOn
    let c_Ψ : ℝ := leftTransNorm Ψ z_min
    have hcΨ_pos : 0 < c_Ψ := by
      have hne1 : z_min ≠ 1 := fun h1 ↦
        hzmin_mem.2 (h1 ▸ mem_interior_iff_mem_nhds.mpr hU₀nhds)
      have hnotstab : z_min ∉ leftStabilizer Ψ := fun hmem ↦
        hne1 (Subgroup.mem_bot.mp (hstab_bot ▸ hmem))
      have hex : ∃ x : G, Ψ (z_min⁻¹ * x) ≠ Ψ x := by
        by_contra hall
        push Not at hall
        exact hnotstab hall
      obtain ⟨x, hx⟩ := hex
      exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hx))
        (abs_left_translate_sub_le hΨ_bdd z_min x)
    -- Conjugation bounds on `K⁻¹` and `U₀`.
    obtain ⟨C_K, hCK1, hCK⟩ :=
      exists_gleasonNorm_conj_le hU₀c hU₀nhds hU₀inv hnss1 hδpos hδ hKc.inv
    obtain ⟨C_U₀, hCU₀1, hCU₀⟩ :=
      exists_gleasonNorm_conj_le hU₀c hU₀nhds hU₀inv hnss1 hδpos hδ hU₀c
    -- Double-difference bound for `D(h, g, x) = (Ψ(g⁻¹ h⁻¹ x) - Ψ(h⁻¹ x)) - (Ψ(g⁻¹ x) - Ψ x)`.
    let C_2 : ℝ := 2 * ((C_K * (μ K).toReal) / (r * r))
    have hC2_nn : 0 ≤ C_2 := by positivity
    have hdouble : ∀ g ∈ U₀, ∀ h : G, ∀ x : G,
        |(Ψ (g⁻¹ * (h⁻¹ * x)) - Ψ (h⁻¹ * x)) - (Ψ (g⁻¹ * x) - Ψ x)| ≤
          ((C_K * (μ K).toReal) / (r * r)) * gleasonNorm U₀ g * gleasonNorm U₀ h :=
      fun g hg h x ↦ by
        have hshift_cont : Continuous (fun y ↦ f (g⁻¹ * y)) :=
          hf_cont.comp (continuous_const_mul _)
        have hshift_supp : ∀ y, y ∉ K → f (g⁻¹ * y) = 0 := fun y hy ↦
          hf_supp _ fun hmem ↦ hy ⟨g, hg, g⁻¹ * y, hmem, mul_inv_cancel_left g y⟩
        have hf_suppK : ∀ y, y ∉ K → f y = 0 := fun y hy ↦
          hf_supp _ fun hmem ↦ hy ⟨1, h1U₀, y, hmem, one_mul y⟩
        have hdiff_z : ∀ z : G, Ψ (g⁻¹ * z) - Ψ z =
            ∫ y, (f (g⁻¹ * y) - f y) * f (y⁻¹ * z) ∂μ := fun z ↦ by
          dsimp only [Ψ]
          rw [rightConv_left_translate, rightConv_sub_left μ hKc hshift_cont hf_cont hf_cont
            hshift_supp hf_suppK]
          rfl
        have hD_eq : (Ψ (g⁻¹ * (h⁻¹ * x)) - Ψ (h⁻¹ * x)) - (Ψ (g⁻¹ * x) - Ψ x) =
            ∫ y, (f (g⁻¹ * y) - f y) * (f (y⁻¹ * (h⁻¹ * x)) - f (y⁻¹ * x)) ∂μ := by
          rw [hdiff_z (h⁻¹ * x), hdiff_z x]
          have hdiff_cont : Continuous (fun y ↦ f (g⁻¹ * y) - f y) := hshift_cont.sub hf_cont
          have hint1 : Integrable (fun y ↦ (f (g⁻¹ * y) - f y) * f (y⁻¹ * (h⁻¹ * x))) μ :=
            integrable_rightConv_integrand μ hKc hdiff_cont hf_cont
              (fun y hy ↦ by rw [hshift_supp y hy, hf_suppK y hy, sub_self]) (h⁻¹ * x)
          have hint2 : Integrable (fun y ↦ (f (g⁻¹ * y) - f y) * f (y⁻¹ * x)) μ :=
            integrable_rightConv_integrand μ hKc hdiff_cont hf_cont
              (fun y hy ↦ by rw [hshift_supp y hy, hf_suppK y hy, sub_self]) x
          rw [← integral_sub hint1 hint2]
          congr 1; ext y; ring
        rw [hD_eq]
        have hset : (∫ y, (f (g⁻¹ * y) - f y) * (f (y⁻¹ * (h⁻¹ * x)) - f (y⁻¹ * x)) ∂μ) =
            ∫ y in K, (f (g⁻¹ * y) - f y) * (f (y⁻¹ * (h⁻¹ * x)) - f (y⁻¹ * x)) ∂μ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
            simp [hshift_supp y hy, hf_suppK y hy]).symm
        rw [hset]
        have hfg_cont : Continuous (fun y ↦ (f (g⁻¹ * y) - f y) *
            (f (y⁻¹ * (h⁻¹ * x)) - f (y⁻¹ * x))) :=
          (hshift_cont.sub hf_cont).mul
            ((hf_cont.comp (continuous_inv.mul continuous_const)).sub
              (hf_cont.comp (continuous_inv.mul continuous_const)))
        have hint1 : IntegrableOn (fun y ↦ ‖(f (g⁻¹ * y) - f y) *
            (f (y⁻¹ * (h⁻¹ * x)) - f (y⁻¹ * x))‖) K μ :=
          hfg_cont.norm.continuousOn.integrableOn_compact hKc
        let B_val : ℝ := (gleasonNorm U₀ g / r) * (C_K * gleasonNorm U₀ h / r)
        have hint2 : IntegrableOn (fun _ : G ↦ B_val) K μ :=
          continuousOn_const.integrableOn_compact hKc
        calc |∫ y in K, (f (g⁻¹ * y) - f y) * (f (y⁻¹ * (h⁻¹ * x)) - f (y⁻¹ * x)) ∂μ|
            = ‖∫ y in K, (f (g⁻¹ * y) - f y) * (f (y⁻¹ * (h⁻¹ * x)) - f (y⁻¹ * x)) ∂μ‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ y in K, ‖(f (g⁻¹ * y) - f y) * (f (y⁻¹ * (h⁻¹ * x)) - f (y⁻¹ * x))‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ in K, B_val ∂μ := by
              refine setIntegral_mono_on hint1 hint2 hKc.isClosed.measurableSet fun y hyK ↦ ?_
              rw [Real.norm_eq_abs, abs_mul]
              have h1 := gleasonBump_left_lipschitz hU₀inv hrpos hφ01 g y
              have hconj_eq : y⁻¹ * (h⁻¹ * x) = (y⁻¹ * h * y)⁻¹ * (y⁻¹ * x) := by
                simp [mul_inv_rev, mul_assoc]
              have h2 : |f (y⁻¹ * (h⁻¹ * x)) - f (y⁻¹ * x)| ≤ C_K * gleasonNorm U₀ h / r := by
                rw [hconj_eq]
                have hlip := gleasonBump_left_lipschitz hU₀inv hrpos hφ01 (y⁻¹ * h * y) (y⁻¹ * x)
                have hconj_le : gleasonNorm U₀ (y⁻¹ * h * y) ≤ C_K * gleasonNorm U₀ h := by
                  have hyinv : y⁻¹ ∈ K⁻¹ := Set.inv_mem_inv.mpr hyK
                  simpa using hCK y⁻¹ hyinv h
                exact le_trans hlip (div_le_div_of_nonneg_right hconj_le (le_of_lt hrpos))
              exact mul_le_mul h1 h2 (abs_nonneg _)
                (div_nonneg (gleasonNorm_nonneg U₀ g) (le_of_lt hrpos))
          _ = μ.real K • B_val := setIntegral_const B_val
          _ = ((C_K * (μ K).toReal) / (r * r)) * gleasonNorm U₀ g * gleasonNorm U₀ h := by
              simp only [Measure.real, smul_eq_mul, B_val]
              ring
    -- Commutator oscillation bound via operator commutator identity.
    have hcomm_osc : ∀ g ∈ U₀, ∀ h ∈ U₀,
        leftTransNorm Ψ (g * h * g⁻¹ * h⁻¹) ≤ C_2 * gleasonNorm U₀ g * gleasonNorm U₀ h :=
      fun g hg h hh ↦ by
        refine leftTransNorm_le fun x ↦ ?_
        have hginv : g⁻¹ ∈ U₀ := by rw [← hU₀inv]; exact Set.inv_mem_inv.mpr hg
        have hhinv : h⁻¹ ∈ U₀ := by rw [← hU₀inv]; exact Set.inv_mem_inv.mpr hh
        let z : G := h⁻¹ * g⁻¹ * x
        have hid : Ψ ((g * h * g⁻¹ * h⁻¹)⁻¹ * x) - Ψ x =
            ((Ψ (h * (g * z)) - Ψ (g * z)) - (Ψ (h * z) - Ψ z)) -
              ((Ψ (g * (h * z)) - Ψ (h * z)) - (Ψ (g * z) - Ψ z)) := by
          have h1 : h * (g * z) = (g * h * g⁻¹ * h⁻¹)⁻¹ * x := by
            dsimp [z]; simp [mul_inv_rev, mul_assoc]
          have h2 : g * (h * z) = x := by
            dsimp [z]; simp [mul_assoc]
          rw [h1, h2]
          ring
        rw [hid]
        have hd1 := hdouble h⁻¹ hhinv g⁻¹ z
        have hd2 := hdouble g⁻¹ hginv h⁻¹ z
        simp only [inv_inv, gleasonNorm_inv hU₀inv] at hd1 hd2
        calc |((Ψ (h * (g * z)) - Ψ (g * z)) - (Ψ (h * z) - Ψ z)) -
                ((Ψ (g * (h * z)) - Ψ (h * z)) - (Ψ (g * z) - Ψ z))|
            ≤ |(Ψ (h * (g * z)) - Ψ (g * z)) - (Ψ (h * z) - Ψ z)| +
                |(Ψ (g * (h * z)) - Ψ (h * z)) - (Ψ (g * z) - Ψ z)| := abs_sub _ _
          _ ≤ ((C_K * (μ K).toReal) / (r * r)) * gleasonNorm U₀ h * gleasonNorm U₀ g +
                ((C_K * (μ K).toReal) / (r * r)) * gleasonNorm U₀ g * gleasonNorm U₀ h :=
              add_le_add hd1 hd2
          _ = C_2 * gleasonNorm U₀ g * gleasonNorm U₀ h := by dsimp [C_2]; ring
    -- Combine small-norm regime (via `c_Ψ`) and large-norm regime (via `C_U₀`).
    let C_final : ℝ := max (C_2 / c_Ψ) ((C_U₀ + 1) * 5 / δ) + 1
    have hCfinal_pos : 0 < C_final := by positivity
    refine ⟨C_final, hCfinal_pos, fun g hg h hh ↦ ?_⟩
    by_cases hsmall : gleasonNorm U₀ g < δ / 5 ∧ gleasonNorm U₀ h < δ / 5
    · let c : G := g * h * g⁻¹ * h⁻¹
      by_cases hc1 : c = 1
      · change gleasonNorm U₀ c ≤ C_final * gleasonNorm U₀ g * gleasonNorm U₀ h
        rw [hc1, gleasonNorm_one]
        exact mul_nonneg (mul_nonneg (le_of_lt hCfinal_pos) (gleasonNorm_nonneg U₀ g))
          (gleasonNorm_nonneg U₀ h)
      · have hcU₀ : c ∈ U₀ := by
          refine mem_of_gleasonNorm_lt hδ ?_
          have htri : gleasonNorm U₀ c ≤ 2 * gleasonNorm U₀ g + 2 * gleasonNorm U₀ h := by
            dsimp [c]
            have h1 := gleasonNorm_mul_le U₀ (g * h * g⁻¹) h⁻¹
            have h2 := gleasonNorm_mul_le U₀ (g * h) g⁻¹
            have h3 := gleasonNorm_mul_le U₀ g h
            rw [gleasonNorm_inv hU₀inv] at h1
            rw [gleasonNorm_inv hU₀inv] at h2
            linarith
          linarith [hsmall.1, hsmall.2]
        have hcpos : 0 < escapeNorm U₀ c := by
          refine lt_of_le_of_ne (escapeNorm_nonneg U₀ c) fun h0 ↦ hc1 ?_
          have hsub : (Subgroup.zpowers c : Set G) ⊆ U₀ := by
            rintro _ ⟨k, rfl⟩
            exact (escapeNorm_eq_zero_iff_zpow h1U₀ hU₀inv c).mp h0.symm k
          exact Subgroup.mem_bot.mp (hnss1 (Subgroup.zpowers c) hsub ▸ Subgroup.mem_zpowers c)
        obtain ⟨N, hNge1, hNeq, hNnot, hNprev⟩ := exists_escapeTime_of_escapeNorm_pos h1U₀ hcpos
        have hNmem : c ^ N ∈ S_ring := by
          refine ⟨?_, fun hi ↦ hNnot (interior_subset hi)⟩
          have hpoweq : c ^ N = c ^ (N - 1) * c := by
            rw [← pow_succ, Nat.sub_add_cancel hNge1]
          rw [hpoweq]
          exact ⟨c ^ (N - 1), hNprev, c, hcU₀, rfl⟩
        have hNosc_ge : c_Ψ ≤ leftTransNorm Ψ (c ^ N) := hzmin_le hNmem
        have hpow_osc : ∀ m : ℕ, leftTransNorm Ψ (c ^ m) ≤ (m : ℝ) * leftTransNorm Ψ c :=
          fun m ↦ by
            induction m with
            | zero => simp [leftTransNorm_one]
            | succ k ih =>
              rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
              exact le_trans (leftTransNorm_mul_le hΨ_bdd (c ^ k) c) (add_le_add ih le_rfl)
        have hNosc_le : leftTransNorm Ψ (c ^ N) ≤ (N : ℝ) * leftTransNorm Ψ c := hpow_osc N
        have hNposR : (0 : ℝ) < (N : ℝ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hNge1
        have hinv_le : (1 : ℝ) / (N : ℝ) ≤ (C_2 / c_Ψ) * gleasonNorm U₀ g * gleasonNorm U₀ h := by
          have h1 : c_Ψ ≤ (N : ℝ) * (C_2 * gleasonNorm U₀ g * gleasonNorm U₀ h) :=
            le_trans hNosc_ge (le_trans hNosc_le
              (mul_le_mul_of_nonneg_left (hcomm_osc g hg h hh) (le_of_lt hNposR)))
          rw [div_le_iff₀ hNposR]
          have h2 : c_Ψ / c_Ψ ≤
              ((N : ℝ) * (C_2 * gleasonNorm U₀ g * gleasonNorm U₀ h)) / c_Ψ :=
            div_le_div_of_nonneg_right h1 (le_of_lt hcΨ_pos)
          rw [div_self (ne_of_gt hcΨ_pos)] at h2
          linarith [show C_2 / c_Ψ * gleasonNorm U₀ g * gleasonNorm U₀ h * (N : ℝ) =
            ((N : ℝ) * (C_2 * gleasonNorm U₀ g * gleasonNorm U₀ h)) / c_Ψ by ring]
        calc gleasonNorm U₀ c ≤ escapeNorm U₀ c := gleasonNorm_le_escapeNorm U₀ c
          _ = (1 : ℝ) / (N : ℝ) := hNeq
          _ ≤ (C_2 / c_Ψ) * gleasonNorm U₀ g * gleasonNorm U₀ h := hinv_le
          _ ≤ C_final * gleasonNorm U₀ g * gleasonNorm U₀ h := by
              have hC : C_2 / c_Ψ ≤ C_final := by
                dsimp [C_final]; linarith [le_max_left (C_2 / c_Ψ) ((C_U₀ + 1) * 5 / δ)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC (gleasonNorm_nonneg U₀ g))
                (gleasonNorm_nonneg U₀ h)
    · rw [not_and_or] at hsmall
      rcases hsmall with hgbig | hhbig
      · push Not at hgbig
        have hle1 : gleasonNorm U₀ (g * h * g⁻¹ * h⁻¹) ≤ (C_U₀ + 1) * gleasonNorm U₀ h := by
          have h1 := gleasonNorm_mul_le U₀ (g * h * g⁻¹) h⁻¹
          rw [gleasonNorm_inv hU₀inv] at h1
          have h2 := hCU₀ g hg h
          linarith
        have hfac : (1 : ℝ) ≤ (5 / δ) * gleasonNorm U₀ g := by
          have := mul_le_mul_of_nonneg_left hgbig (by positivity : (0 : ℝ) ≤ 5 / δ)
          have hcancel : (5 / δ) * (δ / 5) = 1 := by field_simp [ne_of_gt hδpos]
          linarith
        have hC : (C_U₀ + 1) * 5 / δ ≤ C_final := by
          dsimp [C_final]; linarith [le_max_right (C_2 / c_Ψ) ((C_U₀ + 1) * 5 / δ)]
        calc gleasonNorm U₀ (g * h * g⁻¹ * h⁻¹)
            ≤ (C_U₀ + 1) * gleasonNorm U₀ h := hle1
          _ = ((C_U₀ + 1) * 1) * gleasonNorm U₀ h := by ring
          _ ≤ ((C_U₀ + 1) * ((5 / δ) * gleasonNorm U₀ g)) * gleasonNorm U₀ h :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfac (by linarith)) (gleasonNorm_nonneg U₀ h)
          _ = ((C_U₀ + 1) * 5 / δ) * gleasonNorm U₀ g * gleasonNorm U₀ h := by ring
          _ ≤ C_final * gleasonNorm U₀ g * gleasonNorm U₀ h :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC (gleasonNorm_nonneg U₀ g))
                (gleasonNorm_nonneg U₀ h)
      · push Not at hhbig
        have hle1 : gleasonNorm U₀ (g * h * g⁻¹ * h⁻¹) ≤ (C_U₀ + 1) * gleasonNorm U₀ g := by
          have heq : g * h * g⁻¹ * h⁻¹ = g * (h * g⁻¹ * h⁻¹) := by simp [mul_assoc]
          rw [heq]
          have h1 := gleasonNorm_mul_le U₀ g (h * g⁻¹ * h⁻¹)
          have h2 := hCU₀ h hh g⁻¹
          rw [gleasonNorm_inv hU₀inv] at h2
          linarith
        have hfac : (1 : ℝ) ≤ (5 / δ) * gleasonNorm U₀ h := by
          have := mul_le_mul_of_nonneg_left hhbig (by positivity : (0 : ℝ) ≤ 5 / δ)
          have hcancel : (5 / δ) * (δ / 5) = 1 := by field_simp [ne_of_gt hδpos]
          linarith
        have hC : (C_U₀ + 1) * 5 / δ ≤ C_final := by
          dsimp [C_final]; linarith [le_max_right (C_2 / c_Ψ) ((C_U₀ + 1) * 5 / δ)]
        calc gleasonNorm U₀ (g * h * g⁻¹ * h⁻¹)
            ≤ (C_U₀ + 1) * gleasonNorm U₀ g := hle1
          _ = ((C_U₀ + 1) * gleasonNorm U₀ g) * 1 := by ring
          _ ≤ ((C_U₀ + 1) * gleasonNorm U₀ g) * ((5 / δ) * gleasonNorm U₀ h) :=
              mul_le_mul_of_nonneg_left hfac
                (mul_nonneg (by linarith) (gleasonNorm_nonneg U₀ g))
          _ = ((C_U₀ + 1) * 5 / δ) * gleasonNorm U₀ g * gleasonNorm U₀ h := by ring
          _ ≤ C_final * gleasonNorm U₀ g * gleasonNorm U₀ h :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC (gleasonNorm_nonneg U₀ g))
                (gleasonNorm_nonneg U₀ h)

/-- Bundled Gleason metric package on any locally compact Hausdorff group with no small subgroups:
yields a compact symmetric identity neighborhood `U₀`, escape threshold `δ > 0`, conjugation
constant `C_conj ≥ 1` on `U₀`, and commutator contraction constant `C_comm > 0` on `U₀ × U₀`. -/
theorem exists_gleasonNorm_data [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (hnss : TopologicalGroup.HasNoSmallSubgroups G) :
    ∃ (U₀ : Set G) (δ C_conj C_comm : ℝ),
      IsCompact U₀ ∧ U₀ ∈ 𝓝 (1 : G) ∧ U₀⁻¹ = U₀ ∧
      (∀ H : Subgroup G, (H : Set G) ⊆ U₀ ^ 4 → H = ⊥) ∧
      0 < δ ∧ (∀ L : List G, (L.map (escapeNorm U₀)).sum < δ → L.prod ∈ U₀) ∧
      1 ≤ C_conj ∧ (∀ k ∈ U₀, ∀ g : G, gleasonNorm U₀ (k * g * k⁻¹) ≤ C_conj * gleasonNorm U₀ g) ∧
      0 < C_comm ∧ ∀ g ∈ U₀, ∀ h ∈ U₀,
        gleasonNorm U₀ (g * h * g⁻¹ * h⁻¹) ≤ C_comm * gleasonNorm U₀ g * gleasonNorm U₀ h := by
  obtain ⟨Unss, hUnss, hUnss_bot⟩ := hnss
  obtain ⟨W, hWo, h1W, -, hW4⟩ := exists_open_symm_nhds_one_pow_subset hUnss 4
  obtain ⟨U₀, hU₀c, hU₀nhds, hU₀inv, hU₀W⟩ :=
    exists_compact_symm_nhds_one_subset (hWo.mem_nhds h1W)
  have h1U₀ : (1 : G) ∈ U₀ := mem_of_mem_nhds hU₀nhds
  have hnss4 : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ ^ 4 → H = ⊥ := fun H hH ↦
    hUnss_bot H (hH.trans ((Set.pow_subset_pow_left hU₀W).trans hW4))
  have hnss3 : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ ^ 3 → H = ⊥ := fun H hH ↦
    hnss4 H (hH.trans fun x hx ↦ by
      rw [pow_succ]; exact ⟨x, hx, 1, h1U₀, mul_one x⟩)
  have hnss1 : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ → H = ⊥ := fun H hH ↦
    hnss3 H (hH.trans fun x hx ↦ by
      rw [pow_succ, pow_succ, pow_one]
      exact ⟨x * 1, ⟨x, hx, 1, h1U₀, rfl⟩, 1, h1U₀, by simp⟩)
  obtain ⟨δ, hδpos, hδ⟩ := exists_list_prod_mem_of_escapeNorm_sum_lt hU₀c hU₀nhds hU₀inv hnss3
  obtain ⟨C_conj, hCconj1, hCconj⟩ :=
    exists_gleasonNorm_conj_le hU₀c hU₀nhds hU₀inv hnss1 hδpos hδ hU₀c
  obtain ⟨C_comm, hCcomm_pos, hCcomm⟩ :=
    exists_gleasonNorm_commutator_le hU₀c hU₀nhds hU₀inv hnss4 hδpos hδ
  exact ⟨U₀, δ, C_conj, C_comm, hU₀c, hU₀nhds, hU₀inv, hnss4, hδpos, hδ,
    hCconj1, hCconj, hCcomm_pos, hCcomm⟩

end CommutatorContraction

end Group
