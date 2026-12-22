module

public import PaperLib.Geometry.Projective.TopologicalLineArrangements.SemicircleBounds

/-!
# BAD-Line Neighborhood Structure for Csima–Sawyer Discharging

This module analyzes the local neighborhood of an ordinary vertex `q = L₀ ∩ L_q` on a BAD
pseudoline `L₀` ($t_2(L_0) = 2$, $a_2(L_0) = 0$) in a non-near-pencil crossing pseudoline
arrangement:

1. `PaperLib.LineArrangement.IsLineAdjacent`: topological adjacency of two vertices along a
   pseudoline `L` (invariant across crosscut realizations).
2. `PaperLib.LineArrangement.mem_pair_of_isLineAdjacent_at_arc` and
   `PaperLib.LineArrangement.mem_pair_of_isLineAdjacent_at_boundary`: characterize line-adjacent
   vertices inside any antipodal crosscut realization.
3. `PaperLib.LineArrangement.bad_line_adjacent_multiplicity_three`: the two vertices adjacent to
   `q` along `L_q` both have multiplicity `3`, and the four extra lines through them meet `L₀` in
   pairs at the two vertices adjacent to `q` along `L₀`.

## References

- J. Csima and E. T. Sawyer, *There exist $6n/13$ ordinary points*, Discrete Comput. Geom. **9**
  (1993), 187–202, DOI `10.1007/BF02189318`.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped unitInterval LinearAlgebra.Projectivization
open Set Topology LineArrangement TauCeti

namespace PaperLib.LineArrangement

section BadLineStructure

/-- Topological adjacency of two distinct vertices `q, u ∈ vertices 𝒜` along a pseudoline `L`:
there is a continuous path `γ : Path q u` inside `L` whose open interior `γ '' Ioo 0 1` contains
no vertices of `𝒜`. -/
def IsLineAdjacent (𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))) (L : Set (ℙ ℝ (Fin 3 → ℝ)))
    (q u : ℙ ℝ (Fin 3 → ℝ)) : Prop :=
  q ≠ u ∧ q ∈ vertices 𝒜 ∧ u ∈ vertices 𝒜 ∧
  ∃ γ : Path q u, range γ ⊆ L ∧ ∀ s ∈ Ioo (0 : I) 1, γ s ∉ vertices 𝒜

lemma isLineAdjacent_symm {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L : Set (ℙ ℝ (Fin 3 → ℝ))}
    {q u : ℙ ℝ (Fin 3 → ℝ)} (h : IsLineAdjacent 𝒜 L q u) : IsLineAdjacent 𝒜 L u q := by
  obtain ⟨hne, hq, hu, γ, hsub, hmiss⟩ := h
  refine ⟨hne.symm, hu, hq, γ.symm, by rwa [Path.symm_range], fun s hs ↦ ?_⟩
  have h1 : (0 : ℝ) < (s : ℝ) := hs.1
  have h2 : (s : ℝ) < 1 := hs.2
  have hσ : σ s ∈ Ioo (0 : I) 1 :=
    ⟨show (0 : ℝ) < (σ s : ℝ) by rw [unitInterval.coe_symm_eq]; linarith,
     show (σ s : ℝ) < 1 by rw [unitInterval.coe_symm_eq]; linarith⟩
  exact hmiss (σ s) hσ

/-- If `q = L₀ ∩ L_m` in a crosscut realization `R` at `L₀`, and `s_min ≤ s_max` are event
parameters on wire `m` bracketing all vertices on `L_m \ {q}`, then any vertex `u` adjacent to `q`
along `L_m` must be either `R.Φ (R.C.arc m s_min)` or `R.Φ (R.C.arc m s_max)`. -/
lemma mem_pair_of_isLineAdjacent_at_arc
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (harr : IsLineArrangement 𝒜)
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (m : Fin n)
    {s_min s_max : I} (hmin : s_min ∈ Ioo (0 : I) 1) (hmax : s_max ∈ Ioo (0 : I) 1)
    (hmin_v : R.Φ (R.C.arc m s_min) ∈ vertices 𝒜) (hmax_v : R.Φ (R.C.arc m s_max) ∈ vertices 𝒜)
    (hverts : ∀ s ∈ Ioo (0 : I) 1, R.Φ (R.C.arc m s) ∈ vertices 𝒜 → s ∈ Icc s_min s_max)
    {u : ℙ ℝ (Fin 3 → ℝ)}
    (hadj : IsLineAdjacent 𝒜 (R.eL m.castSucc).val
      (R.Φ (R.C.param (Circle.exp (R.C.angle m)) : ℂ)) u) :
    u = R.Φ (R.C.arc m s_min) ∨ u = R.Φ (R.C.arc m s_max) := by
  obtain ⟨hne_qu, _, hu_vert, γ, hγ_sub, hγ_miss⟩ := hadj
  let Lm := (R.eL m.castSucc).val
  let q := R.Φ (R.C.param (Circle.exp (R.C.angle m)) : ℂ)
  have hLm_ne : Lm ≠ L₀ := fun h ↦
    Fin.castSucc_ne_last m
      (R.eL.injective (Subtype.ext (h.trans (congrArg Subtype.val R.eL_last.symm))))
  have hq_mem : q ∈ Lm := by
    have hm := (R.hinc (.inr ⟨R.C.angle m, m, rfl⟩) m.castSucc).mp
      ((R.C.memVertex_inr_castSucc _ m).mpr rfl)
    rwa [R.Φ_eV_inr] at hm
  have hLm_eq : Lm = R.Φ '' (R.C.arc m '' Icc (0 : I) 1) := by
    ext p; constructor
    · intro hp
      by_cases hpL : p ∈ L₀
      · have huniq := isLineArrangement_iff.mp harr Lm (R.eL m.castSucc).property L₀ hL₀ hLm_ne
        have hpq : p = q := (huniq.choose_spec.2 _ ⟨hp, hpL⟩).trans
          (huniq.choose_spec.2 _ ⟨hq_mem, R.Φ_param_mem _⟩).symm
        exact ⟨R.C.arc m 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by rw [(R.C.arc m).source, hpq]⟩
      · obtain ⟨z, hzI, rfl⟩ := R.Φ_bij_inside.surjOn hpL
        obtain ⟨s, hs, rfl⟩ := (R.Φ_arc_char m z).mpr ⟨hzI, hp⟩
        exact ⟨R.C.arc m s, ⟨s, Ioo_subset_Icc_self hs, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, _, rfl⟩, rfl⟩
      rcases eq_or_lt_of_le (show (0 : I) ≤ s from s.property.1) with rfl | hs0
      · rw [(R.C.arc m).source]; exact hq_mem
      · rcases eq_or_lt_of_le (show s ≤ (1 : I) from s.property.2) with rfl | hs1
        · rw [(R.C.arc m).target]
          have h1 : R.Φ (R.C.param (-Circle.exp (R.C.angle m)) : ℂ) = q :=
            (R.Φ_param_eq_iff _ _).mpr (Or.inr rfl)
          rwa [h1]
        · exact ((R.Φ_arc_char m _).mp ⟨s, ⟨hs0, hs1⟩, rfl⟩).2
  have hu_Lm : u ∈ Lm := γ.target ▸ hγ_sub ⟨1, rfl⟩
  have hu_notL₀ : u ∉ L₀ := fun huL₀ ↦ by
    have huniq := isLineArrangement_iff.mp harr Lm (R.eL m.castSucc).property L₀ hL₀ hLm_ne
    exact hne_qu ((huniq.choose_spec.2 _ ⟨hq_mem, R.Φ_param_mem _⟩).trans
      (huniq.choose_spec.2 _ ⟨hu_Lm, huL₀⟩).symm)
  obtain ⟨zu, hzuI, rfl⟩ := R.Φ_bij_inside.surjOn hu_notL₀
  obtain ⟨su, hsuI, rfl⟩ := (R.Φ_arc_char m zu).mpr ⟨hzuI, hu_Lm⟩
  have hsu_Icc : su ∈ Icc s_min s_max := hverts su hsuI hu_vert
  by_contra hnot
  push Not at hnot
  have hsu_Ioo : su ∈ Ioo s_min s_max :=
    ⟨lt_of_le_of_ne hsu_Icc.1 (fun h ↦ hnot.1 (h ▸ rfl)),
     lt_of_le_of_ne hsu_Icc.2 (fun h ↦ hnot.2 (h ▸ rfl))⟩
  let K_mid : Set (ℙ ℝ (Fin 3 → ℝ)) := R.Φ '' (R.C.arc m '' Icc s_min s_max)
  let K_out : Set (ℙ ℝ (Fin 3 → ℝ)) := R.Φ '' (R.C.arc m '' (Icc 0 s_min ∪ Icc s_max 1))
  have hKmid_closed : IsClosed K_mid :=
    ((isCompact_Icc.image (R.C.arc m).continuous).image R.continuous_Φ).isClosed
  have hKout_closed : IsClosed K_out :=
    (((isCompact_Icc.union isCompact_Icc).image (R.C.arc m).continuous).image
      R.continuous_Φ).isClosed
  have hcov : Lm ⊆ K_mid ∪ K_out := by
    rw [hLm_eq]; rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩
    by_cases h1 : s ≤ s_min
    · exact Or.inr ⟨_, ⟨s, Or.inl ⟨s.property.1, h1⟩, rfl⟩, rfl⟩
    · by_cases h2 : s_max ≤ s
      · exact Or.inr ⟨_, ⟨s, Or.inr ⟨h2, s.property.2⟩, rfl⟩, rfl⟩
      · exact Or.inl ⟨_, ⟨s, ⟨le_of_not_ge h1, le_of_not_ge h2⟩, rfl⟩, rfl⟩
  have hq_not_mid : q ∉ K_mid := by
    rintro ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    have hsI : s ∈ Ioo (0 : I) 1 := ⟨hmin.1.trans_le hs.1, hs.2.trans_lt hmax.2⟩
    exact R.Φ_bij_inside.mapsTo (R.C.arc_interior m s hsI) (hEq.symm ▸ R.Φ_param_mem _)
  have hu_not_out : R.Φ (R.C.arc m su) ∉ K_out := by
    rintro ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    rcases eq_or_lt_of_le (show (0 : I) ≤ s from s.property.1) with rfl | hs0
    · rw [(R.C.arc m).source] at hEq; exact hu_notL₀ (hEq ▸ R.Φ_param_mem _)
    · rcases eq_or_lt_of_le (show s ≤ (1 : I) from s.property.2) with rfl | hs1
      · rw [(R.C.arc m).target] at hEq; exact hu_notL₀ (hEq ▸ R.Φ_param_mem _)
      · have hs_eq : s = su := R.C.arc_injective m
          (R.Φ_bij_inside.injOn (R.C.arc_interior m s ⟨hs0, hs1⟩) (R.C.arc_interior m su hsuI) hEq)
        subst hs_eq
        rcases hs with h1 | h2
        · exact not_lt_of_ge h1.2 hsu_Ioo.1
        · exact not_lt_of_ge h2.1 hsu_Ioo.2
  have hinter_sub : K_mid ∩ K_out ⊆ {R.Φ (R.C.arc m s_min), R.Φ (R.C.arc m s_max)} := by
    rintro p ⟨⟨_, ⟨s₁, hs₁, rfl⟩, rfl⟩, ⟨_, ⟨s₂, hs₂, rfl⟩, hEq⟩⟩
    have hs₁I : s₁ ∈ Ioo (0 : I) 1 := ⟨hmin.1.trans_le hs₁.1, hs₁.2.trans_lt hmax.2⟩
    rcases eq_or_lt_of_le (show (0 : I) ≤ s₂ from s₂.property.1) with rfl | hs20
    · rw [(R.C.arc m).source] at hEq
      exact False.elim (R.Φ_bij_inside.mapsTo (R.C.arc_interior m s₁ hs₁I) (hEq ▸ R.Φ_param_mem _))
    · rcases eq_or_lt_of_le (show s₂ ≤ (1 : I) from s₂.property.2) with rfl | hs21
      · rw [(R.C.arc m).target] at hEq
        exact False.elim
          (R.Φ_bij_inside.mapsTo (R.C.arc_interior m s₁ hs₁I) (hEq ▸ R.Φ_param_mem _))
      · have hs_eq : s₂ = s₁ := R.C.arc_injective m
          (R.Φ_bij_inside.injOn (R.C.arc_interior m s₂ ⟨hs20, hs21⟩)
            (R.C.arc_interior m s₁ hs₁I) hEq)
        subst hs_eq
        rcases hs₂ with h1 | h2
        · exact Or.inl (by rw [le_antisymm hs₁.1 h1.2])
        · exact Or.inr (by rw [le_antisymm hs₁.2 h2.1]; rfl)
  have hS_sub : γ '' Ioo (0 : I) 1 ⊆ K_midᶜ ∪ K_outᶜ := by
    rintro p ⟨t, ht, rfl⟩
    by_contra hnot_u
    rw [mem_union, not_or, mem_compl_iff, mem_compl_iff, not_not, not_not] at hnot_u
    rcases hinter_sub hnot_u with h1 | h2
    · exact hγ_miss t ht (h1 ▸ hmin_v)
    · exact hγ_miss t ht (h2 ▸ hmax_v)
  have hne1 : (γ '' Ioo (0 : I) 1 ∩ K_midᶜ).Nonempty := by
    have h0_in : (0 : I) ∈ γ ⁻¹' K_midᶜ := by simpa [γ.source] using hq_not_mid
    have hopen := hKmid_closed.isOpen_compl.preimage γ.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_in
    let t : I := ⟨min (ε / 2) (1 / 2), ⟨by positivity, by linarith [min_le_right (ε / 2) (1 / 2)]⟩⟩
    have ht_Ioo : t ∈ Ioo (0 : I) 1 :=
      ⟨Subtype.mk_lt_mk.mpr (lt_min (half_pos hε) (by norm_num)),
       Subtype.mk_lt_mk.mpr (lt_of_le_of_lt (min_le_right _ _) (by norm_num))⟩
    have ht_ball : t ∈ Metric.ball (0 : I) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |min (ε / 2) (1 / 2) - 0| < ε
      rw [sub_zero, abs_of_pos (lt_min (half_pos hε) (by norm_num))]
      linarith [min_le_left (ε / 2) (1 / 2)]
    exact ⟨γ t, ⟨t, ht_Ioo, rfl⟩, hball ht_ball⟩
  have hne2 : (γ '' Ioo (0 : I) 1 ∩ K_outᶜ).Nonempty := by
    have h1_in : (1 : I) ∈ γ ⁻¹' K_outᶜ := by simpa [γ.target] using hu_not_out
    have hopen := hKout_closed.isOpen_compl.preimage γ.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 1 h1_in
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
    let t : I := ⟨1 - δ, ⟨by linarith, by linarith⟩⟩
    have ht_Ioo : t ∈ Ioo (0 : I) 1 :=
      ⟨Subtype.mk_lt_mk.mpr (by change 0 < 1 - δ; linarith),
       Subtype.mk_lt_mk.mpr (by change 1 - δ < 1; linarith)⟩
    have ht_ball : t ∈ Metric.ball (1 : I) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(1 - δ) - 1| < ε
      rw [show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      linarith [min_le_left (ε / 2) (1 / 2)]
    exact ⟨γ t, ⟨t, ht_Ioo, rfl⟩, hball ht_ball⟩
  have hconn : IsPreconnected (γ '' Ioo (0 : I) 1) :=
    isPreconnected_Ioo.image γ γ.continuous.continuousOn
  obtain ⟨z, ⟨t, _, rfl⟩, hz1, hz2⟩ := hconn K_midᶜ K_outᶜ hKmid_closed.isOpen_compl
    hKout_closed.isOpen_compl hS_sub hne1 hne2
  rcases hcov (hγ_sub ⟨t, rfl⟩) with h1 | h2
  · exact hz1 h1
  · exact hz2 h2

/-- If `θ₀ < θ₁ ≤ θ₂ < π` in `R` with `θ₀` the strictly smallest wire angle and every other wire
angle in `Icc θ₁ θ₂`, then any vertex `u` adjacent to `q = Φ(param(exp θ₀))` along `L₀` is either
`Φ(param(exp θ₁))` or `Φ(param(exp θ₂))`. -/
lemma mem_pair_of_isLineAdjacent_at_boundary
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n)
    {m₀ m₁ m₂ : Fin n}
    (h01 : R.C.angle m₀ < R.C.angle m₁)
    (hbrack : ∀ k : Fin n, k = m₀ ∨ R.C.angle k ∈ Icc (R.C.angle m₁) (R.C.angle m₂))
    {u : ℙ ℝ (Fin 3 → ℝ)}
    (hadj : IsLineAdjacent 𝒜 L₀ (R.Φ (R.C.param (Circle.exp (R.C.angle m₀)) : ℂ)) u) :
    u = R.Φ (R.C.param (Circle.exp (R.C.angle m₁)) : ℂ) ∨
      u = R.Φ (R.C.param (Circle.exp (R.C.angle m₂)) : ℂ) := by
  obtain ⟨hne_qu, _, hu_vert, γ, hγ_sub, hγ_miss⟩ := hadj
  let θ₀ := R.C.angle m₀; let θ₁ := R.C.angle m₁; let θ₂ := R.C.angle m₂
  have hθ₀ := R.C.angle_mem m₀; have hθ₁ := R.C.angle_mem m₁; have hθ₂ := R.C.angle_mem m₂
  let f : ℝ → ℙ ℝ (Fin 3 → ℝ) := fun θ ↦ R.Φ (R.C.param (Circle.exp θ) : ℂ)
  have hf_cont : Continuous f :=
    R.continuous_Φ.comp
      (continuous_subtypeVal.comp (R.C.param.continuous.comp Circle.exp.continuous))
  have hL₀_eq : L₀ = f '' Icc 0 Real.pi := by
    ext p; constructor
    · intro hp
      obtain ⟨uC, rfl⟩ := R.Φ_param_surj p hp
      obtain ⟨θ, hθ_eq⟩ := Circle.exp_surjective uC
      let k : ℤ := ⌊θ / Real.pi⌋
      let θ' : ℝ := θ - (k : ℝ) * Real.pi
      have hθ'_mem : θ' ∈ Ico 0 Real.pi := by
        have hlo : (k : ℝ) ≤ θ / Real.pi := Int.floor_le (θ / Real.pi)
        have hhi : θ / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one (θ / Real.pi)
        have hpi := Real.pi_pos
        exact ⟨by have := (le_div_iff₀ hpi).mp hlo; linarith,
          by have := (div_lt_iff₀ hpi).mp hhi; linarith⟩
      refine ⟨θ', Ico_subset_Icc_self hθ'_mem, ?_⟩
      change R.Φ (R.C.param (Circle.exp θ') : ℂ) = R.Φ (R.C.param uC : ℂ)
      rw [← hθ_eq, R.Φ_param_eq_iff]
      have hexp_k : Circle.exp ((k : ℝ) * Real.pi) = 1 ∨ Circle.exp ((k : ℝ) * Real.pi) = -1 := by
        have hpi_e : Circle.exp Real.pi = (-1 : Circle) := Subtype.ext Complex.exp_pi_mul_I
        have hz_exp : Circle.exp ((k : ℝ) * Real.pi) = (Circle.exp Real.pi) ^ k := by
          rw [← Circle.exp_zsmul]; simp [zsmul_eq_mul]
        rw [hz_exp, hpi_e]
        have hsq : (-1 : Circle) ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq, neg_one_mul, neg_neg]
        rcases Int.even_or_odd k with ⟨r, hk⟩ | ⟨r, hk⟩
        · left; rw [hk, ← two_mul, zpow_mul, hsq, one_zpow]
        · right; rw [hk, zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
      have hadd : Circle.exp θ = Circle.exp θ' * Circle.exp ((k : ℝ) * Real.pi) := by
        rw [← Circle.exp_add]; congr 1; dsimp [θ']; ring
      rcases hexp_k with h1 | h2
      · left; rw [hadd, h1, mul_one]
      · right; rw [hadd, h2, mul_neg_one, neg_neg]
    · rintro ⟨θ, -, rfl⟩; exact R.Φ_param_mem _
  have hu_L₀ : u ∈ L₀ := γ.target ▸ hγ_sub ⟨1, rfl⟩
  -- Express `u = f (R.C.angle mu)` for some wire `mu`!
  obtain ⟨mu, hmu_eq⟩ : ∃ mu : Fin n, u = f (R.C.angle mu) := by
    let v : ↥(vertices 𝒜) := ⟨u, hu_vert⟩
    rcases h : R.eV.symm v with z | θ
    · exfalso
      have hv_eq : R.Φ z.val = u := by
        rw [← R.Φ_eV_inl z, ← h]; exact congrArg Subtype.val (R.eV.apply_symm_apply v)
      exact R.Φ_bij_inside.mapsTo (R.C.affineVertices_subset_jordanInside z.property)
          (hv_eq.symm ▸ hu_L₀)
    · obtain ⟨mu, hmu⟩ := θ.property
      refine ⟨mu, ?_⟩
      have hv_eq : (R.eV (.inr θ)).val = u := by
        rw [← h]; exact congrArg Subtype.val (R.eV.apply_symm_apply v)
      rw [← hv_eq, R.Φ_eV_inr θ, hmu]
  have hmu_ne0 : mu ≠ m₀ := fun h ↦ hne_qu (hmu_eq.trans (h ▸ rfl)).symm
  have hmu_Icc : R.C.angle mu ∈ Icc θ₁ θ₂ := (hbrack mu).resolve_left hmu_ne0
  by_contra hnot
  push Not at hnot
  have hmu_Ioo : R.C.angle mu ∈ Ioo θ₁ θ₂ :=
    ⟨lt_of_le_of_ne hmu_Icc.1 (fun h ↦ hnot.1 (hmu_eq.trans (by simp [f, θ₁, h]))),
     lt_of_le_of_ne hmu_Icc.2 (fun h ↦ hnot.2 (hmu_eq.trans (by simp [f, θ₂, h])))⟩
  let K_mid : Set (ℙ ℝ (Fin 3 → ℝ)) := f '' Icc θ₁ θ₂
  let K_out : Set (ℙ ℝ (Fin 3 → ℝ)) := f '' (Icc 0 θ₁ ∪ Icc θ₂ Real.pi)
  have hKmid_closed : IsClosed K_mid := (isCompact_Icc.image hf_cont).isClosed
  have hKout_closed : IsClosed K_out := ((isCompact_Icc.union isCompact_Icc).image hf_cont).isClosed
  have hcov : L₀ ⊆ K_mid ∪ K_out := by
    rw [hL₀_eq]; rintro _ ⟨θ, ⟨h0, hpi⟩, rfl⟩
    by_cases h1 : θ ≤ θ₁
    · exact Or.inr ⟨θ, Or.inl ⟨h0, h1⟩, rfl⟩
    · by_cases h2 : θ₂ ≤ θ
      · exact Or.inr ⟨θ, Or.inr ⟨h2, hpi⟩, rfl⟩
      · exact Or.inl ⟨θ, ⟨le_of_not_ge h1, le_of_not_ge h2⟩, rfl⟩
  have hf_eq_of_Ioo : ∀ {a b : ℝ}, a ∈ Ioo 0 Real.pi → b ∈ Ioo 0 Real.pi → f a = f b → a = b := by
    intro a b ha hb hEq
    rw [R.Φ_param_eq_iff] at hEq
    rcases hEq with h1 | h2
    · exact circle_exp_eq_of_mem_Ioo ha hb h1
    · exact False.elim (circle_exp_ne_neg_of_mem_Ioo ha hb h2)
  have hf_not_end : ∀ {a : ℝ}, a ∈ Ioo 0 Real.pi → f a ≠ f 0 ∧ f a ≠ f Real.pi := by
    intro a ha
    constructor <;> intro hEq
    · rw [R.Φ_param_eq_iff] at hEq
      rcases hEq with h1 | h2
      · exact circle_exp_ne_one_of_mem_Ioo ha (by simpa using h1)
      · exact circle_exp_ne_neg_one_of_mem_Ioo ha (by simpa using h2)
    · rw [R.Φ_param_eq_iff] at hEq
      have hpi_e : Circle.exp Real.pi = (-1 : Circle) := Subtype.ext Complex.exp_pi_mul_I
      rw [hpi_e] at hEq
      rcases hEq with h1 | h2
      · exact circle_exp_ne_neg_one_of_mem_Ioo ha h1
      · exact circle_exp_ne_one_of_mem_Ioo ha (by simpa using h2)
  have hq_not_mid : f θ₀ ∉ K_mid := by
    rintro ⟨θ, hθ, hEq⟩
    have hθI : θ ∈ Ioo 0 Real.pi := ⟨hθ₁.1.trans_le hθ.1, hθ.2.trans_lt hθ₂.2⟩
    have := hf_eq_of_Ioo hθI hθ₀ hEq
    linarith [hθ.1]
  have hu_not_out : u ∉ K_out := by
    rw [hmu_eq]; rintro ⟨θ, hθ, hEq⟩
    rcases hθ with ⟨h0, h1⟩ | ⟨h2, hpi⟩
    · rcases eq_or_lt_of_le h0 with rfl | h0'
      · exact (hf_not_end (R.C.angle_mem mu)).1 hEq.symm
      · have := hf_eq_of_Ioo ⟨h0', h1.trans_lt hθ₁.2⟩ (R.C.angle_mem mu) hEq
        linarith [hmu_Ioo.1]
    · rcases eq_or_lt_of_le hpi with rfl | hpi'
      · exact (hf_not_end (R.C.angle_mem mu)).2 hEq.symm
      · have := hf_eq_of_Ioo ⟨hθ₂.1.trans_le h2, hpi'⟩ (R.C.angle_mem mu) hEq
        linarith [hmu_Ioo.2]
  have hinter_sub : K_mid ∩ K_out ⊆ {f θ₁, f θ₂} := by
    rintro p ⟨⟨a, ha, rfl⟩, ⟨b, hb, hEq⟩⟩
    have haI : a ∈ Ioo 0 Real.pi := ⟨hθ₁.1.trans_le ha.1, ha.2.trans_lt hθ₂.2⟩
    rcases hb with ⟨h0, h1⟩ | ⟨h2, hpi⟩
    · rcases eq_or_lt_of_le h0 with rfl | h0'
      · exact False.elim ((hf_not_end haI).1 hEq.symm)
      · have := hf_eq_of_Ioo ⟨h0', h1.trans_lt hθ₁.2⟩ haI hEq
        exact Or.inl (by rw [show a = θ₁ by linarith [ha.1, h1]])
    · rcases eq_or_lt_of_le hpi with rfl | hpi'
      · exact False.elim ((hf_not_end haI).2 hEq.symm)
      · have := hf_eq_of_Ioo ⟨hθ₂.1.trans_le h2, hpi'⟩ haI hEq
        exact Or.inr (by rw [show a = θ₂ by linarith [ha.2, h2]]; rfl)
  have h1_v : f θ₁ ∈ vertices 𝒜 := by
    have := (R.eV (.inr ⟨θ₁, m₁, rfl⟩)).property; rwa [R.Φ_eV_inr] at this
  have h2_v : f θ₂ ∈ vertices 𝒜 := by
    have := (R.eV (.inr ⟨θ₂, m₂, rfl⟩)).property; rwa [R.Φ_eV_inr] at this
  have hS_sub : γ '' Ioo (0 : I) 1 ⊆ K_midᶜ ∪ K_outᶜ := by
    rintro p ⟨t, ht, rfl⟩
    by_contra hnot_u
    rw [mem_union, not_or, mem_compl_iff, mem_compl_iff, not_not, not_not] at hnot_u
    rcases hinter_sub hnot_u with h1 | h2
    · exact hγ_miss t ht (h1 ▸ h1_v)
    · exact hγ_miss t ht (h2 ▸ h2_v)
  have hne1 : (γ '' Ioo (0 : I) 1 ∩ K_midᶜ).Nonempty := by
    have h0_in : (0 : I) ∈ γ ⁻¹' K_midᶜ := by simpa [γ.source] using hq_not_mid
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hKmid_closed.isOpen_compl.preimage γ.continuous)
      0 h0_in
    let t : I := ⟨min (ε / 2) (1 / 2), ⟨by positivity, by linarith [min_le_right (ε / 2) (1 / 2)]⟩⟩
    have ht_Ioo : t ∈ Ioo (0 : I) 1 :=
      ⟨Subtype.mk_lt_mk.mpr (lt_min (half_pos hε) (by norm_num)),
       Subtype.mk_lt_mk.mpr (lt_of_le_of_lt (min_le_right _ _) (by norm_num))⟩
    have ht_ball : t ∈ Metric.ball (0 : I) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |min (ε / 2) (1 / 2) - 0| < ε
      rw [sub_zero, abs_of_pos (lt_min (half_pos hε) (by norm_num))]
      linarith [min_le_left (ε / 2) (1 / 2)]
    exact ⟨γ t, ⟨t, ht_Ioo, rfl⟩, hball ht_ball⟩
  have hne2 : (γ '' Ioo (0 : I) 1 ∩ K_outᶜ).Nonempty := by
    have h1_in : (1 : I) ∈ γ ⁻¹' K_outᶜ := by simpa [γ.target] using hu_not_out
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hKout_closed.isOpen_compl.preimage γ.continuous)
      1 h1_in
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let t : I := ⟨1 - δ, ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith⟩⟩
    have ht_Ioo : t ∈ Ioo (0 : I) 1 :=
      ⟨Subtype.mk_lt_mk.mpr (by change 0 < 1 - δ; linarith [min_le_right (ε / 2) (1 / 2)]),
       Subtype.mk_lt_mk.mpr (by change 1 - δ < 1; linarith)⟩
    have ht_ball : t ∈ Metric.ball (1 : I) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(1 - δ) - 1| < ε
      rw [show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      linarith [min_le_left (ε / 2) (1 / 2)]
    exact ⟨γ t, ⟨t, ht_Ioo, rfl⟩, hball ht_ball⟩
  have hconn : IsPreconnected (γ '' Ioo (0 : I) 1) :=
    isPreconnected_Ioo.image γ γ.continuous.continuousOn
  obtain ⟨z, ⟨t, _, rfl⟩, hz1, hz2⟩ := hconn K_midᶜ K_outᶜ hKmid_closed.isOpen_compl
    hKout_closed.isOpen_compl hS_sub hne1 hne2
  rcases hcov (hγ_sub ⟨t, rfl⟩) with h1 | h2
  · exact hz1 h1
  · exact hz2 h2

/-- Two consecutive boundary angles on `L₀` (with no wire angle strictly between them) produce
adjacent vertices along `L₀`. -/
lemma isLineAdjacent_boundary_of_no_between
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) {m₁ m₂ : Fin n}
    (hlt : R.C.angle m₁ < R.C.angle m₂)
    (hno : ∀ k : Fin n, ¬ (R.C.angle m₁ < R.C.angle k ∧ R.C.angle k < R.C.angle m₂)) :
    IsLineAdjacent 𝒜 L₀ (R.Φ (R.C.param (Circle.exp (R.C.angle m₁)) : ℂ))
      (R.Φ (R.C.param (Circle.exp (R.C.angle m₂)) : ℂ)) := by
  have h1 := R.C.angle_mem m₁; have h2 := R.C.angle_mem m₂
  let γ := boundaryArc R.C (R.C.angle m₁) (R.C.angle m₂)
  have hγ_range : range γ = (fun θ ↦ (R.C.param (Circle.exp θ) : ℂ)) ''
      Icc (R.C.angle m₁) (R.C.angle m₂) := range_boundaryArc R.C hlt
  have hγ_inj : Function.Injective γ :=
    boundaryArc_injective R.C hlt (by linarith [h1.1, h2.2])
  refine ⟨?_, ?_, ?_, γ.map R.continuous_Φ, ?_, ?_⟩
  · intro hEq
    rw [R.Φ_param_eq_iff] at hEq
    rcases hEq with ha | hb
    · linarith [circle_exp_eq_of_mem_Ioo h1 h2 ha]
    · exact circle_exp_ne_neg_of_mem_Ioo h1 h2 hb
  · have := (R.eV (.inr ⟨R.C.angle m₁, m₁, rfl⟩)).property; rwa [R.Φ_eV_inr] at this
  · have := (R.eV (.inr ⟨R.C.angle m₂, m₂, rfl⟩)).property; rwa [R.Φ_eV_inr] at this
  · rintro _ ⟨s, rfl⟩
    have hmem : γ s ∈ range γ := ⟨s, rfl⟩
    rw [hγ_range] at hmem
    obtain ⟨θ, -, hθ⟩ := hmem
    change R.Φ (γ s) ∈ L₀
    rw [← hθ]; exact R.Φ_param_mem _
  · intro s hs hv
    have hmem : γ s ∈ range γ := ⟨s, rfl⟩
    rw [hγ_range] at hmem
    obtain ⟨θ, hθ_Icc, hθ_eq⟩ := hmem
    have hθ_ne1 : θ ≠ R.C.angle m₁ := fun h ↦
      hs.1.ne' (hγ_inj (hθ_eq.symm.trans (by rw [h, γ.source])))
    have hθ_ne2 : θ ≠ R.C.angle m₂ := fun h ↦
      hs.2.ne (hγ_inj (hθ_eq.symm.trans (by rw [h, γ.target])))
    have hθ_Ioo : θ ∈ Ioo (R.C.angle m₁) (R.C.angle m₂) :=
      ⟨lt_of_le_of_ne hθ_Icc.1 hθ_ne1.symm, lt_of_le_of_ne hθ_Icc.2 hθ_ne2⟩
    have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨h1.1.trans hθ_Ioo.1, hθ_Ioo.2.trans h2.2⟩
    have hv' : R.Φ (R.C.param (Circle.exp θ) : ℂ) ∈ vertices 𝒜 := by
      change R.Φ (γ s) ∈ vertices 𝒜 at hv; rwa [← hθ_eq] at hv
    let v : ↥(vertices 𝒜) := ⟨R.Φ (R.C.param (Circle.exp θ) : ℂ), hv'⟩
    rcases h : R.eV.symm v with z | φ
    · have hv_eq : R.Φ z.val = R.Φ (R.C.param (Circle.exp θ) : ℂ) := by
        rw [← R.Φ_eV_inl z, ← h]; exact congrArg Subtype.val (R.eV.apply_symm_apply v)
      exact R.Φ_bij_inside.mapsTo (R.C.affineVertices_subset_jordanInside z.property)
        (hv_eq.symm ▸ R.Φ_param_mem _)
    · obtain ⟨k, hk⟩ := φ.property
      have hv_eq : R.Φ (R.C.param (Circle.exp (R.C.angle k)) : ℂ) =
          R.Φ (R.C.param (Circle.exp θ) : ℂ) := by
        have h1' := congrArg Subtype.val (R.eV.apply_symm_apply v)
        rw [h, R.Φ_eV_inr] at h1'
        rw [← hk] at h1'
        exact h1'
      rw [R.Φ_param_eq_iff] at hv_eq
      rcases hv_eq with ha | hb
      · exact hno k (circle_exp_eq_of_mem_Ioo (R.C.angle_mem k) hθ_pi ha ▸ hθ_Ioo)
      · exact circle_exp_ne_neg_of_mem_Ioo (R.C.angle_mem k) hθ_pi hb

/-- **BAD-line neighborhood theorem**: on a BAD line `L₀` (`t₂(L₀) = 2`, `a₂(L₀) = 0`) in a
non-near-pencil arrangement, for every ordinary vertex `q ∈ ordinaryVerticesOn 𝒜 L₀` with unique
other line `L_q ∈ 𝒜` (`L_q ≠ L₀`, `q ∈ L_q`), there exist:
- two distinct vertices `v_first, v_last ∈ vertices 𝒜` on `L_q` of **multiplicity 3**,
  capturing all vertices adjacent to `q` along `L_q`;
- two distinct vertices `v_prev, v_next ∈ vertices 𝒜` on `L₀` adjacent to `q` along `L₀`;
- four lines `a₁, a₃, c₁, c₃ ∈ 𝒜 \ {L₀, L_q}` with `a₁ ≠ a₃`, `c₁ ≠ c₃`,
  `v_first ∈ a₁ ∩ a₃`, `v_last ∈ c₁ ∩ c₃`, `v_prev ∈ a₁ ∩ c₁`, and `v_next ∈ a₃ ∩ c₃`. -/
theorem bad_line_adjacent_multiplicity_three
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜)
    (hnotnp : ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p < 𝒜.ncard - 1)
    {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))} (hL₀ : L₀ ∈ 𝒜)
    (ht2 : ordinaryCountOn 𝒜 L₀ = 2) (ha0 : apexTriangleCount 𝒜 L₀ = 0)
    {q : ℙ ℝ (Fin 3 → ℝ)} (hq : q ∈ ordinaryVerticesOn 𝒜 L₀)
    {L_q : Set (ℙ ℝ (Fin 3 → ℝ))} (hLq : L_q ∈ 𝒜) (hLq_ne : L_q ≠ L₀) (hq_Lq : q ∈ L_q) :
    ∃ (v_first v_last v_prev v_next : ℙ ℝ (Fin 3 → ℝ))
      (a₁ a₃ c₁ c₃ : Set (ℙ ℝ (Fin 3 → ℝ))),
      v_first ≠ v_last ∧ v_first ∈ vertices 𝒜 ∧ v_last ∈ vertices 𝒜 ∧
      v_first ∈ L_q ∧ v_last ∈ L_q ∧
      multiplicity 𝒜 v_first = 3 ∧ multiplicity 𝒜 v_last = 3 ∧
      IsLineAdjacent 𝒜 L_q q v_first ∧ IsLineAdjacent 𝒜 L_q q v_last ∧
      (∀ u, IsLineAdjacent 𝒜 L_q q u → u = v_first ∨ u = v_last) ∧
      v_prev ≠ v_next ∧ IsLineAdjacent 𝒜 L₀ q v_prev ∧ IsLineAdjacent 𝒜 L₀ q v_next ∧
      a₁ ∈ 𝒜 ∧ a₃ ∈ 𝒜 ∧ c₁ ∈ 𝒜 ∧ c₃ ∈ 𝒜 ∧
      a₁ ≠ L₀ ∧ a₁ ≠ L_q ∧ a₃ ≠ L₀ ∧ a₃ ≠ L_q ∧ a₁ ≠ a₃ ∧
      c₁ ≠ L₀ ∧ c₁ ≠ L_q ∧ c₃ ≠ L₀ ∧ c₃ ≠ L_q ∧ c₁ ≠ c₃ ∧
      v_first ∈ a₁ ∧ v_first ∈ a₃ ∧ v_last ∈ c₁ ∧ v_last ∈ c₃ ∧
      v_prev ∈ a₁ ∧ v_prev ∈ c₁ ∧ v_next ∈ a₃ ∧ v_next ∈ c₃ := by
  have hno_apex : ∀ F v, ¬ IsApexTriangle 𝒜 F v L₀ := fun F v hF ↦ by
    have hpos :=
      (Set.ncard_pos (finite_apexTrianglesOn hfin hcross L₀)).mpr
        ⟨F, mem_apexTrianglesOn_iff.mpr ⟨v, hF⟩⟩
    rw [apexTriangleCount_def] at ha0; omega
  rw [ordinaryCountOn_def] at ht2
  obtain ⟨p₁, p₂, hp_ne, hp_set⟩ := Set.ncard_eq_two.mp ht2
  have hq_in : q ∈ ({p₁, p₂} : Set _) := hp_set ▸ hq
  -- Let `p` be the OTHER ordinary vertex on `L₀`
  obtain ⟨p, hp_ord, hpq_ne, hord_pair⟩ :
      ∃ p, p ∈ ordinaryVerticesOn 𝒜 L₀ ∧ p ≠ q ∧ ordinaryVerticesOn 𝒜 L₀ = {p, q} := by
    rcases hq_in with rfl | rfl
    · exact ⟨p₂, hp_set ▸ Or.inr rfl, hp_ne.symm, by rw [hp_set, Set.pair_comm]⟩
    · exact ⟨p₁, hp_set ▸ Or.inl rfl, hp_ne, hp_set⟩
  have hq_vert : q ∈ vertices 𝒜 := (mem_ordinaryVerticesOn_iff.mp hq).1
  have hq_m2 : multiplicity 𝒜 q = 2 := (mem_ordinaryVerticesOn_iff.mp hq).2.1
  have hq_L₀ : q ∈ L₀ := (mem_ordinaryVerticesOn_iff.mp hq).2.2
  have h3 : 3 ≤ 𝒜.ncard := by
    have h4 := hnotnp q hq_vert
    omega
  obtain ⟨R₀⟩ := exists_antipodalCrosscutRealization_at hfin hcross.isTopologicalLineArrangement
    (by omega) hnotp L₀ hL₀
  have hn2 : 2 ≤ 𝒜.ncard - 1 := by omega
  -- Locate wire `m_p` through `p` and rotate `R₀` immediately before `m_p`
  have hex_mp : ∃ m_p : Fin (𝒜.ncard - 1),
      R₀.Φ (R₀.C.param (Circle.exp (R₀.C.angle m_p)) : ℂ) = p := by
    let v : ↥(vertices 𝒜) := ⟨p, (mem_ordinaryVerticesOn_iff.mp hp_ord).1⟩
    rcases h : R₀.eV.symm v with z | θ
    · exfalso
      have hv_eq : R₀.Φ z.val = p := by
        rw [← R₀.Φ_eV_inl z, ← h]; exact congrArg Subtype.val (R₀.eV.apply_symm_apply v)
      exact R₀.Φ_bij_inside.mapsTo (R₀.C.affineVertices_subset_jordanInside z.property)
        (hv_eq.symm ▸ (mem_ordinaryVerticesOn_iff.mp hp_ord).2.2)
    · obtain ⟨m_p, hm_p⟩ := θ.property
      have hv_eq : (R₀.eV (.inr θ)).val = p := by
        rw [← h]; exact congrArg Subtype.val (R₀.eV.apply_symm_apply v)
      exact ⟨m_p, by rw [← hv_eq, R₀.Φ_eV_inr θ, hm_p]⟩
  obtain ⟨m_p, hm_p⟩ := hex_mp
  have huniq_mp : ∀ k, R₀.C.angle k = R₀.C.angle m_p → k = m_p :=
    (mem_ordinaryVerticesOn_iff_angle_unique R₀ m_p).mp (hm_p.symm ▸ hp_ord)
  obtain ⟨φ, hφ_pi, hφ_av, hmin_mp'⟩ := R₀.exists_cut_before m_p
  have hmin_mp : ∀ j : Fin (𝒜.ncard - 1), j ≠ m_p →
      (R₀.rotate φ hφ_pi hφ_av).C.angle m_p < (R₀.rotate φ hφ_pi hφ_av).C.angle j :=
    fun j hj ↦ hmin_mp' j (fun h ↦ hj (huniq_mp j h))
  let R := R₀.rotate φ hφ_pi hφ_av
  obtain ⟨S⟩ := R.C.exists_sweepWitness
  have hpos := numEvents_pos_of_not_isPencil_at hnotp hn2 R S
  -- Wire `0` = `m_p` (strictly smallest angle)
  have h0_eq : S.eSort ⟨0, by omega⟩ = m_p := by
    by_contra hne
    have hlt := hmin_mp (S.eSort ⟨0, by omega⟩) hne
    have hle := S.angle_mono
      (show (⟨0, by omega⟩ : Fin (𝒜.ncard - 1)) ≤ S.eSort.symm m_p from Nat.zero_le _)
    dsimp only at hle
    rw [S.eSort.apply_symm_apply] at hle
    exact not_lt_of_ge hle hlt
  -- Locate wire `iq` corresponding to `L_q`
  have hLq_wire : ∃ mq : Fin (𝒜.ncard - 1), (R.eL mq.castSucc).val = L_q := by
    let a : Fin (𝒜.ncard - 1 + 1) := R.eL.symm ⟨L_q, hLq⟩
    have hMa : (R.eL a).val = L_q := congrArg Subtype.val (R.eL.apply_symm_apply ⟨L_q, hLq⟩)
    revert hMa
    refine Fin.lastCases (fun hMa ↦ False.elim (hLq_ne (by rw [← hMa, R.eL_last])))
      (fun m hMa ↦ ⟨m, hMa⟩) a
  obtain ⟨mq, hmq_L⟩ := hLq_wire
  let iq : Fin (𝒜.ncard - 1) := S.eSort.symm mq
  have hiq_L : (R.eL (S.eSort iq).castSucc).val = L_q := by simpa [iq] using hmq_L
  have hq_eq : R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort iq))) : ℂ) = q := by
    have hmem_v : R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort iq))) : ℂ) ∈ L_q := by
      have hm := (R.hinc (.inr ⟨R.C.angle (S.eSort iq), S.eSort iq, rfl⟩)
        (S.eSort iq).castSucc).mp ((R.C.memVertex_inr_castSucc _ _).mpr rfl)
      rwa [R.Φ_eV_inr, hiq_L] at hm
    obtain ⟨u, -, huniq⟩ := isLineArrangement_iff.mp hcross.isLineArrangement L_q hLq L₀ hL₀ hLq_ne
    exact (huniq _ ⟨hmem_v, R.Φ_param_mem _⟩).trans (huniq _ ⟨hq_Lq, hq_L₀⟩).symm
  have hp_in_R : R.Φ (R.C.param (Circle.exp (R.C.angle m_p)) : ℂ) = p := by
    have hne_L : (R₀.eL m_p.castSucc).val ≠ L₀ := fun h ↦
      Fin.castSucc_ne_last m_p
        (R₀.eL.injective (Subtype.ext (h.trans (congrArg Subtype.val R₀.eL_last.symm))))
    have h1 : R.Φ (R.C.param (Circle.exp (R.C.angle m_p)) : ℂ) ∈ (R₀.eL m_p.castSucc).val := by
      have hm := (R.hinc (.inr ⟨R.C.angle m_p, m_p, rfl⟩) m_p.castSucc).mp
        ((R.C.memVertex_inr_castSucc _ m_p).mpr rfl)
      rwa [R.Φ_eV_inr, R₀.rotate_eL φ hφ_pi hφ_av] at hm
    have h2 : p ∈ (R₀.eL m_p.castSucc).val := by
      have hm := (R₀.hinc (.inr ⟨R₀.C.angle m_p, m_p, rfl⟩) m_p.castSucc).mp
        ((R₀.C.memVertex_inr_castSucc _ m_p).mpr rfl)
      rwa [R₀.Φ_eV_inr, hm_p] at hm
    obtain ⟨u, -, huniq⟩ := isLineArrangement_iff.mp hcross.isLineArrangement
      _ (R₀.eL m_p.castSucc).property L₀ hL₀ hne_L
    exact (huniq _ ⟨h1, R.Φ_param_mem _⟩).trans
      (huniq _ ⟨h2, (mem_ordinaryVerticesOn_iff.mp hp_ord).2.2⟩).symm
  have huniq_iq : ∀ k, R.C.angle k = R.C.angle (S.eSort iq) → k = S.eSort iq :=
    (mem_ordinaryVerticesOn_iff_angle_unique R (S.eSort iq)).mp (hq_eq.symm ▸ hq)
  have hord_wire : ∀ k : Fin (𝒜.ncard - 1),
      R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort k))) : ℂ) ∈ ordinaryVerticesOn 𝒜 L₀ →
      k = ⟨0, by omega⟩ ∨ k = iq := by
    intro k hk
    rw [hord_pair] at hk
    rcases hk with hp_k | hq_k
    · left
      have hEq := hp_k.trans hp_in_R.symm
      rw [R.Φ_param_eq_iff] at hEq
      rcases hEq with h1 | h2
      · have hang_eq := circle_exp_eq_of_mem_Ioo (R.C.angle_mem _) (R.C.angle_mem _) h1
        by_contra hne0
        have hne_mp : S.eSort k ≠ m_p := fun h ↦ hne0 (S.eSort.injective (h.trans h0_eq.symm))
        exact (hmin_mp _ hne_mp).ne' hang_eq
      · exact False.elim (circle_exp_ne_neg_of_mem_Ioo (R.C.angle_mem _) (R.C.angle_mem _) h2)
    · right
      have hEq := hq_k.trans hq_eq.symm
      rw [R.Φ_param_eq_iff] at hEq
      rcases hEq with h1 | h2
      · exact S.eSort.injective
          (huniq_iq _ (circle_exp_eq_of_mem_Ioo (R.C.angle_mem _) (R.C.angle_mem _) h1))
      · exact False.elim (circle_exp_ne_neg_of_mem_Ioo (R.C.angle_mem _) (R.C.angle_mem _) h2)
  -- Wire `0` ends at slot `n - 1`
  have h0_end : (S.W.permAt S.W.numEvents ⟨0, by omega⟩).val = (𝒜.ncard - 1) - 1 := by
    have hgt : ∀ k : Fin (𝒜.ncard - 1), k ≠ ⟨0, by omega⟩ →
        S.W.permAt S.W.numEvents k < S.W.permAt S.W.numEvents ⟨0, by omega⟩ := fun k hk ↦
      sweep_crossing_lt_iff S (h0_eq.symm ▸ hmin_mp (S.eSort k)
        (fun h ↦ hk (S.eSort.injective (h.trans h0_eq.symm))))
    by_contra hne
    have hlt : (S.W.permAt S.W.numEvents ⟨0, by omega⟩).val < (𝒜.ncard - 1) - 1 := by
      have := (S.W.permAt S.W.numEvents ⟨0, by omega⟩).isLt; omega
    let top : Fin (𝒜.ncard - 1) := ⟨(𝒜.ncard - 1) - 1, by omega⟩
    let k := (S.W.permAt S.W.numEvents).symm top
    have hk_ne : k ≠ ⟨0, by omega⟩ := fun h ↦ by
      have : top = S.W.permAt S.W.numEvents ⟨0, by omega⟩ := by rw [← h]; simp [k]
      have hv := congrArg Fin.val this; dsimp [top] at hv; omega
    have hlt' := hgt k hk_ne
    have hkv : (S.W.permAt S.W.numEvents k).val = (𝒜.ncard - 1) - 1 := by simp [k, top]
    have : (S.W.permAt S.W.numEvents k).val < (S.W.permAt S.W.numEvents ⟨0, by omega⟩).val := hlt'
    omega
  -- Event `t₀ = 0` must have size 3 with unique interior wire `iq`!
  let t₀ : Fin S.W.numEvents := ⟨0, hpos⟩
  have hne2_t₀ : S.W.rightIdx t₀ ≠ S.W.leftIdx t₀ + 1 := fun hs2 ↦ by
    obtain ⟨-, -, T, -, hApex, -, -, -, -⟩ :=
      first_event_size_two_apexTriangle hcross.isLineArrangement R S hpos hs2
    exact hno_apex _ _ hApex
  have hge2_t₀ : S.W.leftIdx t₀ + 2 ≤ S.W.rightIdx t₀ := by have := S.W.lt_idx t₀; omega
  have hmid_t₀ : ∀ s : ℕ, S.W.leftIdx t₀ < s → s < S.W.rightIdx t₀ → s = iq.val := fun s h1 h2 ↦ by
    let ks : Fin (𝒜.ncard - 1) := ⟨s, lt_trans h2 (S.W.rightIdx_lt t₀)⟩
    rcases hord_wire ks (strict_interior_first_is_ordinary R S hpos h1 h2) with h0 | hiq
    · have : s = 0 := congrArg Fin.val h0; omega
    · exact congrArg Fin.val hiq
  have hsz3_t₀ : S.W.rightIdx t₀ = S.W.leftIdx t₀ + 2 := by
    by_contra hne
    have h1 := hmid_t₀ (S.W.leftIdx t₀ + 1) (by omega) (by omega)
    have h2 := hmid_t₀ (S.W.leftIdx t₀ + 2) (by omega) (by omega)
    omega
  have hiq_val_t₀ : iq.val = S.W.leftIdx t₀ + 1 :=
    (hmid_t₀ (S.W.leftIdx t₀ + 1) (by omega) (by omega)).symm
  -- Event `tlast = numEvents - 1` must ALSO have size 3 with unique interior wire `iq`!
  let tlast : Fin S.W.numEvents := ⟨S.W.numEvents - 1, by omega⟩
  have hne2_tl : S.W.rightIdx tlast ≠ S.W.leftIdx tlast + 1 := fun hs2 ↦ by
    obtain ⟨T, -, hApex, -, -, -⟩ :=
      last_event_size_two_apexTriangle hcross.isLineArrangement R S hpos hs2
    exact hno_apex _ _ hApex
  have hge2_tl : S.W.leftIdx tlast + 2 ≤ S.W.rightIdx tlast := by have := S.W.lt_idx tlast; omega
  have hmid_tl : ∀ (s : ℕ) (_ : S.W.leftIdx tlast < s) (h2 : s < S.W.rightIdx tlast),
      (S.W.permAt tlast.val).symm ⟨s, lt_trans h2 (S.W.rightIdx_lt tlast)⟩ = iq := by
    intro s h1 h2
    let ks := (S.W.permAt tlast.val).symm ⟨s, lt_trans h2 (S.W.rightIdx_lt tlast)⟩
    have hks_slot : (S.W.permAt tlast.val ks).val = s := by simp [ks]
    rcases hord_wire ks (strict_interior_last_is_ordinary R S hpos
      (by rw [hks_slot]; exact h1) (by rw [hks_slot]; exact h2)) with h0 | hiq
    · exfalso
      have h0_in : S.W.inEvent tlast ⟨0, by omega⟩ := by
        rw [WiringDiagram.inEvent_iff, ← h0, hks_slot]; omega
      have hstep : S.W.numEvents = tlast.val + 1 := by dsimp [tlast]; omega
      have hval := S.W.permAt_succ_val_of_inEvent h0_in
      rw [← hstep, h0_end, ← h0, hks_slot] at hval
      have := S.W.rightIdx_lt tlast
      omega
    · exact hiq
  have hsz3_tl : S.W.rightIdx tlast = S.W.leftIdx tlast + 2 := by
    by_contra hne
    have h1 := hmid_tl (S.W.leftIdx tlast + 1) (by omega) (by omega)
    have h2 := hmid_tl (S.W.leftIdx tlast + 2) (by omega) (by omega)
    have heq := (S.W.permAt tlast.val).symm.injective (h1.trans h2.symm)
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  have hiq_slot_tl : (S.W.permAt tlast.val iq).val = S.W.leftIdx tlast + 1 := by
    have h1 := hmid_tl (S.W.leftIdx tlast + 1) (by omega) (by omega)
    rw [← h1]; simp
  -- `t₀ ≠ tlast`: if `t₀ = tlast`, then `numEvents = 1`, so `mult (evtVert t₀) = 3` implies
  -- `n = 3` (since `0` crosses every wire!), contradicting `not near-pencil` (`3 < 4 - 1 = 3`!).
  have ht_ne : t₀ ≠ tlast := by
    intro hEq
    have hnum1 : S.W.numEvents = 1 := by
      have hv := congrArg Fin.val hEq; dsimp [t₀, tlast] at hv; omega
    -- Every wire `k > 0` crosses wire `0`, so must be in the unique event `t₀`!
    have hall : ∀ k : Fin (𝒜.ncard - 1), S.W.inEvent t₀ k := by
      intro k
      by_cases hk0 : k = ⟨0, by omega⟩
      · subst hk0
        -- Wire `0` crosses wire `1` at `t₀`!
        have hsl : S.W.slope ⟨0, by omega⟩ ≠ S.W.slope ⟨1, by omega⟩ := fun h ↦ by
          have := (S.slope_eq_iff _ _).mp h
          have hne : S.eSort ⟨1, by omega⟩ ≠ m_p := fun heq ↦ by
            have := S.eSort.injective (heq.trans h0_eq.symm)
            have hv := congrArg Fin.val this; dsimp at hv; omega
          exact (hmin_mp _ hne).ne (h0_eq ▸ this)
        obtain ⟨t', ht', -⟩ := S.W.existsUnique_crossing ⟨0, by omega⟩ ⟨1, by omega⟩ hsl
        have : t' = t₀ := Fin.ext (by have := t'.isLt; dsimp [t₀]; omega)
        exact this ▸ ht'.1
      · have hsl : S.W.slope ⟨0, by omega⟩ ≠ S.W.slope k := fun h ↦ by
          have := (S.slope_eq_iff _ _).mp h
          have hne : S.eSort k ≠ m_p := fun heq ↦ hk0 (S.eSort.injective (heq.trans h0_eq.symm))
          exact (hmin_mp _ hne).ne (h0_eq ▸ this)
        obtain ⟨t', ht', -⟩ := S.W.existsUnique_crossing ⟨0, by omega⟩ k hsl
        have : t' = t₀ := Fin.ext (by have := t'.isLt; dsimp [t₀]; omega)
        exact this ▸ ht'.2
    have h0_in : S.W.leftIdx t₀ = 0 := by
      have h := hall ⟨0, by omega⟩
      rw [WiringDiagram.inEvent_iff] at h
      have h1 := h.1
      change S.W.leftIdx t₀ ≤ (S.W.permAt 0 ⟨0, by omega⟩).val at h1
      rw [S.W.permAt_zero] at h1; simp only [Equiv.Perm.coe_one, id_eq] at h1; omega
    have hlast_in : S.W.rightIdx t₀ = (𝒜.ncard - 1) - 1 := by
      have h := hall ⟨(𝒜.ncard - 1) - 1, by omega⟩
      rw [WiringDiagram.inEvent_iff] at h
      have h2 := h.2
      change (S.W.permAt 0 ⟨(𝒜.ncard - 1) - 1, by omega⟩).val ≤ S.W.rightIdx t₀ at h2
      rw [S.W.permAt_zero] at h2; simp only [Equiv.Perm.coe_one, id_eq] at h2
      have hlt := S.W.rightIdx_lt t₀; omega
    have hmult_t0 := multiplicity_affine_eq_event_size R S t₀
    have hlt_np := hnotnp _ (mem_vertices_evtVert R S t₀)
    omega
  -- Extract the 4 wires `ia1, ia3` (in `t₀`) and `ic1, ic3` (in `tlast`)!
  let ia1 : Fin (𝒜.ncard - 1) := ⟨S.W.leftIdx t₀, by have := S.W.rightIdx_lt t₀; omega⟩
  let ia3 : Fin (𝒜.ncard - 1) := ⟨S.W.rightIdx t₀, S.W.rightIdx_lt t₀⟩
  let ic1 : Fin (𝒜.ncard - 1) := (S.W.permAt tlast.val).symm
    ⟨S.W.leftIdx tlast, by have := S.W.rightIdx_lt tlast; omega⟩
  let ic3 : Fin (𝒜.ncard - 1) := (S.W.permAt tlast.val).symm
    ⟨S.W.rightIdx tlast, S.W.rightIdx_lt tlast⟩
  have hia1_in : S.W.inEvent t₀ ia1 := by
    rw [WiringDiagram.inEvent_iff]
    change S.W.leftIdx t₀ ≤ (S.W.permAt 0 ia1).val ∧ (S.W.permAt 0 ia1).val ≤ S.W.rightIdx t₀
    rw [S.W.permAt_zero]; simp only [Equiv.Perm.coe_one, id_eq]; dsimp [ia1]; omega
  have hiq_in_t₀ : S.W.inEvent t₀ iq := by
    rw [WiringDiagram.inEvent_iff]
    change S.W.leftIdx t₀ ≤ (S.W.permAt 0 iq).val ∧ (S.W.permAt 0 iq).val ≤ S.W.rightIdx t₀
    rw [S.W.permAt_zero]; simp only [Equiv.Perm.coe_one, id_eq]; omega
  have hia3_in : S.W.inEvent t₀ ia3 := by
    rw [WiringDiagram.inEvent_iff]
    change S.W.leftIdx t₀ ≤ (S.W.permAt 0 ia3).val ∧ (S.W.permAt 0 ia3).val ≤ S.W.rightIdx t₀
    rw [S.W.permAt_zero]; simp only [Equiv.Perm.coe_one, id_eq]; dsimp [ia3]; omega
  have hic1_slot : (S.W.permAt tlast.val ic1).val = S.W.leftIdx tlast := by simp [ic1]
  have hic3_slot : (S.W.permAt tlast.val ic3).val = S.W.rightIdx tlast := by simp [ic3]
  have hic1_in : S.W.inEvent tlast ic1 := by
    rw [WiringDiagram.inEvent_iff]; exact ⟨hic1_slot.ge, by rw [hic1_slot, hsz3_tl]; omega⟩
  have hiq_in_tl : S.W.inEvent tlast iq := by
    rw [WiringDiagram.inEvent_iff]
    exact ⟨by rw [hiq_slot_tl]; omega, by rw [hiq_slot_tl, hsz3_tl]; omega⟩
  have hic3_in : S.W.inEvent tlast ic3 := by
    rw [WiringDiagram.inEvent_iff]; exact ⟨by rw [hic3_slot, hsz3_tl]; omega, hic3_slot.le⟩
  -- Angles of `ia1, ia3` immediately bracket `iq` (since `ia1 = iq - 1`, `ia3 = iq + 1`!)
  have hang_a1_q : R.C.angle (S.eSort ia1) < R.C.angle (S.eSort iq) :=
    angle_lt_of_inEvent_lt S hia1_in hiq_in_t₀
      (Fin.lt_def.mpr (by
        change (S.W.permAt 0 ia1).val < (S.W.permAt 0 iq).val
        rw [S.W.permAt_zero]; simp only [Equiv.Perm.coe_one, id_eq]; dsimp [ia1]; omega))
  have hang_q_a3 : R.C.angle (S.eSort iq) < R.C.angle (S.eSort ia3) :=
    angle_lt_of_inEvent_lt S hiq_in_t₀ hia3_in
      (Fin.lt_def.mpr (by
        change (S.W.permAt 0 iq).val < (S.W.permAt 0 ia3).val
        rw [S.W.permAt_zero]; simp only [Equiv.Perm.coe_one, id_eq]; dsimp [ia3]; omega))
  have hno_a1_q : ∀ k, ¬ (R.C.angle (S.eSort ia1) < R.C.angle k ∧
      R.C.angle k < R.C.angle (S.eSort iq)) := by
    rintro k ⟨h1, h2⟩
    let j := S.eSort.symm k
    have hjk : R.C.angle (S.eSort j) = R.C.angle k := by simp [j]
    have hji1 : ia1 < j := lt_of_not_ge fun hge ↦ not_le_of_gt h1 (hjk ▸ S.angle_mono hge)
    have hjiq : j < iq := lt_of_not_ge fun hge ↦ not_le_of_gt h2 (hjk ▸ S.angle_mono hge)
    have : ia1.val < j.val ∧ j.val < iq.val := ⟨hji1, hjiq⟩
    dsimp [ia1] at this; omega
  have hno_q_a3 : ∀ k, ¬ (R.C.angle (S.eSort iq) < R.C.angle k ∧
      R.C.angle k < R.C.angle (S.eSort ia3)) := by
    rintro k ⟨h1, h2⟩
    let j := S.eSort.symm k
    have hjk : R.C.angle (S.eSort j) = R.C.angle k := by simp [j]
    have hjiq : iq < j := lt_of_not_ge fun hge ↦ not_le_of_gt h1 (hjk ▸ S.angle_mono hge)
    have hji3 : j < ia3 := lt_of_not_ge fun hge ↦ not_le_of_gt h2 (hjk ▸ S.angle_mono hge)
    have : iq.val < j.val ∧ j.val < ia3.val := ⟨hjiq, hji3⟩
    dsimp [ia3] at this; omega
  -- Angles of `ic1, ic3` ALSO immediately bracket `iq` (using `permAt numEvents`!),
  -- hence `angle ic1 = angle ia1` and `angle ic3 = angle ia3`!
  have hang_c1_q : R.C.angle (S.eSort ic1) < R.C.angle (S.eSort iq) :=
    angle_lt_of_inEvent_lt S hic1_in hiq_in_tl
      (Fin.lt_def.mpr (by rw [hic1_slot, hiq_slot_tl]; omega))
  have hang_q_c3 : R.C.angle (S.eSort iq) < R.C.angle (S.eSort ic3) :=
    angle_lt_of_inEvent_lt S hiq_in_tl hic3_in
      (Fin.lt_def.mpr (by rw [hiq_slot_tl, hic3_slot, hsz3_tl]; omega))
  have hstep : S.W.numEvents = tlast.val + 1 := by dsimp [tlast]; omega
  have hend_c3 : (S.W.permAt S.W.numEvents ic3).val = S.W.leftIdx tlast := by
    rw [hstep, S.W.permAt_succ_val_of_inEvent hic3_in, hic3_slot]; omega
  have hend_iq : (S.W.permAt S.W.numEvents iq).val = S.W.leftIdx tlast + 1 := by
    rw [hstep, S.W.permAt_succ_val_of_inEvent hiq_in_tl, hiq_slot_tl, hsz3_tl]; omega
  have hend_c1 : (S.W.permAt S.W.numEvents ic1).val = S.W.rightIdx tlast := by
    rw [hstep, S.W.permAt_succ_val_of_inEvent hic1_in, hic1_slot]; omega
  have hang_c1_eq : R.C.angle (S.eSort ic1) = R.C.angle (S.eSort ia1) := by
    rcases lt_trichotomy (R.C.angle (S.eSort ic1)) (R.C.angle (S.eSort ia1)) with hlt | hEq | hgt
    · exfalso
      have h1 := sweep_crossing_lt_iff S hang_a1_q
      have h2 := sweep_crossing_lt_iff S hlt
      have ha1_lo : S.W.leftIdx tlast + 1 < (S.W.permAt S.W.numEvents ia1).val :=
        hend_iq ▸ Fin.lt_def.mp h1
      have ha1_hi : (S.W.permAt S.W.numEvents ia1).val < S.W.rightIdx tlast :=
        hend_c1 ▸ Fin.lt_def.mp h2
      omega
    · exact hEq
    · exact False.elim (hno_a1_q (S.eSort ic1) ⟨hgt, hang_c1_q⟩)
  have hang_c3_eq : R.C.angle (S.eSort ic3) = R.C.angle (S.eSort ia3) := by
    rcases lt_trichotomy (R.C.angle (S.eSort ic3)) (R.C.angle (S.eSort ia3)) with hlt | hEq | hgt
    · exact False.elim (hno_q_a3 (S.eSort ic3) ⟨hang_q_c3, hlt⟩)
    · exact hEq
    · exfalso
      have h1 := sweep_crossing_lt_iff S hgt
      have h2 := sweep_crossing_lt_iff S hang_q_a3
      have ha3_lo : S.W.leftIdx tlast < (S.W.permAt S.W.numEvents ia3).val :=
        hend_c3 ▸ Fin.lt_def.mp h1
      have ha3_hi : (S.W.permAt S.W.numEvents ia3).val < S.W.leftIdx tlast + 1 :=
        hend_iq ▸ Fin.lt_def.mp h2
      omega
  -- Now assemble all witnesses!
  let v_first := R.Φ (S.evtVert t₀)
  let v_last := R.Φ (S.evtVert tlast)
  let v_prev := R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort ia1))) : ℂ)
  let v_next := R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort ia3))) : ℂ)
  let a₁ := (R.eL (S.eSort ia1).castSucc).val
  let a₃ := (R.eL (S.eSort ia3).castSucc).val
  let c₁ := (R.eL (S.eSort ic1).castSucc).val
  let c₃ := (R.eL (S.eSort ic3).castSucc).val
  have hvf_ne_vl : v_first ≠ v_last := fun h ↦
    ht_ne (S.evtVert_inj (R.Φ_bij_inside.injOn
      (R.C.affineVertices_subset_jordanInside (S.evtVert_mem t₀))
      (R.C.affineVertices_subset_jordanInside (S.evtVert_mem tlast)) h))
  have hvp_ne_vn : v_prev ≠ v_next := fun h ↦ by
    rw [R.Φ_param_eq_iff] at h
    rcases h with h1 | h2
    · linarith [circle_exp_eq_of_mem_Ioo (R.C.angle_mem _) (R.C.angle_mem _) h1]
    · exact circle_exp_ne_neg_of_mem_Ioo (R.C.angle_mem _) (R.C.angle_mem _) h2
  obtain ⟨smin, hsmin_Ioo, hsmin_eq⟩ := (S.inEvent_iff t₀ iq).mp hiq_in_t₀
  obtain ⟨smax, hsmax_Ioo, hsmax_eq⟩ := (S.inEvent_iff tlast iq).mp hiq_in_tl
  have hverts_iq : ∀ s ∈ Ioo (0 : I) 1, R.Φ (R.C.arc (S.eSort iq) s) ∈ vertices 𝒜 →
      s ∈ Icc smin smax := by
    intro s hs hv
    let v : ↥(vertices 𝒜) := ⟨R.Φ (R.C.arc (S.eSort iq) s), hv⟩
    have haff : R.C.arc (S.eSort iq) s ∈ R.C.affineVertices := by
      rcases h : R.eV.symm v with z | θ
      · have hz_eq : R.Φ z.val = R.Φ (R.C.arc (S.eSort iq) s) := by
          rw [← R.Φ_eV_inl z, ← h]; exact congrArg Subtype.val (R.eV.apply_symm_apply v)
        have := R.Φ_bij_inside.injOn (R.C.affineVertices_subset_jordanInside z.property)
          (R.C.arc_interior _ s hs) hz_eq
        exact this ▸ z.property
      · exfalso
        have hL : R.Φ (R.C.arc (S.eSort iq) s) ∈ L₀ := by
          have hv_eq := congrArg Subtype.val (R.eV.apply_symm_apply v)
          rw [h, R.Φ_eV_inr] at hv_eq
          change R.Φ (R.C.param (Circle.exp θ.val) : ℂ) = R.Φ (R.C.arc (S.eSort iq) s) at hv_eq
          exact hv_eq ▸ R.Φ_param_mem _
        exact R.Φ_bij_inside.mapsTo (R.C.arc_interior _ s hs) hL
    obtain ⟨t', ht'⟩ := S.evtVert_surj _ haff
    have ht'_iq : S.W.inEvent t' iq := (S.inEvent_iff t' iq).mpr (ht'.symm ▸ ⟨s, hs, rfl⟩)
    constructor
    · rcases eq_or_lt_of_le (show t₀ ≤ t' from Nat.zero_le t'.val) with h0 | hgt
      · subst h0
        exact (R.C.arc_injective _ (hsmin_eq.trans ht')).le
      · exact (S.param_lt_of_lt iq hgt hiq_in_t₀ ht'_iq hsmin_eq ht'.symm).le
    · have hle_tl : t' ≤ tlast := by
        change t'.val ≤ S.W.numEvents - 1; have := t'.isLt; omega
      rcases eq_or_lt_of_le hle_tl with rfl | hlt
      · exact (R.C.arc_injective _ (ht'.symm.trans hsmax_eq.symm)).le
      · exact (S.param_lt_of_lt iq hlt ht'_iq hiq_in_tl ht'.symm hsmax_eq).le
  have hadj_Lq : ∀ u, IsLineAdjacent 𝒜 L_q q u → u = v_first ∨ u = v_last := by
    intro u hu
    have hmem := mem_pair_of_isLineAdjacent_at_arc hcross.isLineArrangement R (S.eSort iq)
      hsmin_Ioo hsmax_Ioo (hsmin_eq.symm ▸ mem_vertices_evtVert R S t₀)
      (hsmax_eq.symm ▸ mem_vertices_evtVert R S tlast) hverts_iq
      (by rwa [hiq_L, hq_eq])
    rwa [hsmin_eq, hsmax_eq] at hmem
  have hq_ne_vf : q ≠ v_first := fun h ↦ by
    dsimp [v_first] at h
    exact R.Φ_bij_inside.mapsTo (R.C.affineVertices_subset_jordanInside (S.evtVert_mem t₀))
      (h ▸ hq_L₀)
  have hq_ne_vl : q ≠ v_last := fun h ↦ by
    dsimp [v_last] at h
    exact R.Φ_bij_inside.mapsTo (R.C.affineVertices_subset_jordanInside (S.evtVert_mem tlast))
      (h ▸ hq_L₀)
  have h_arc_sub_Lq : ∀ s : I, R.Φ (R.C.arc (S.eSort iq) s) ∈ L_q := by
    intro s
    by_cases hs0 : s = 0
    · subst hs0; rw [(R.C.arc (S.eSort iq)).source, hq_eq]; exact hq_Lq
    · by_cases hs1 : s = 1
      · subst hs1
        rw [(R.C.arc (S.eSort iq)).target, (R.Φ_param_eq_iff _ _).mpr (Or.inr rfl), hq_eq]
        exact hq_Lq
      · have hsI : s ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne (show (0 : I) ≤ s from s.property.1) (Ne.symm hs0),
            lt_of_le_of_ne (show s ≤ (1 : I) from s.property.2) hs1⟩
        exact hiq_L ▸ ((R.Φ_arc_char (S.eSort iq) _).mp ⟨s, hsI, rfl⟩).2
  have hadj_q_vf : IsLineAdjacent 𝒜 L_q q v_first := by
    refine ⟨hq_ne_vf, hq_vert, mem_vertices_evtVert R S t₀, ?_⟩
    let p₀ := subPath (R.C.arc (S.eSort iq)) hsmin_Ioo.1
    let γ₀ := p₀.map R.continuous_Φ
    have hsrc : R.Φ (R.C.arc (S.eSort iq) 0) = q := by
      rw [(R.C.arc (S.eSort iq)).source, hq_eq]
    have htgt : R.Φ (R.C.arc (S.eSort iq) smin) = v_first := by
      rw [hsmin_eq]
    refine ⟨γ₀.cast hsrc.symm htgt.symm, ?_, ?_⟩
    · rintro _ ⟨r, rfl⟩
      have hmem : p₀ r ∈ Set.range p₀ := ⟨r, rfl⟩
      rw [range_subPath] at hmem
      obtain ⟨s, -, hs⟩ := hmem
      change R.Φ (p₀ r) ∈ L_q
      rw [← hs]
      exact h_arc_sub_Lq s
    · intro r hr hvr
      have hmem : p₀ r ∈ Set.range p₀ := ⟨r, rfl⟩
      rw [range_subPath] at hmem
      obtain ⟨s, hsIcc, hs_eq⟩ := hmem
      have hp_inj := subPath_injective (R.C.arc_injective (S.eSort iq)) hsmin_Ioo.1
      have hs0 : s ≠ 0 := fun h ↦
        hr.1.ne' (hp_inj (hs_eq.symm.trans ((congrArg (R.C.arc (S.eSort iq)) h).trans
          p₀.source.symm)))
      have hss : s ≠ smin := fun h ↦
        hr.2.ne (hp_inj (hs_eq.symm.trans ((congrArg (R.C.arc (S.eSort iq)) h).trans
          p₀.target.symm)))
      have hs_Ioo : s ∈ Ioo (0 : I) smin :=
        ⟨lt_of_le_of_ne hsIcc.1 (Ne.symm hs0), lt_of_le_of_ne hsIcc.2 hss⟩
      have hvr' : R.Φ (R.C.arc (S.eSort iq) s) ∈ vertices 𝒜 := by
        change R.Φ (p₀ r) ∈ vertices 𝒜 at hvr
        rwa [← hs_eq] at hvr
      have hbounds := hverts_iq s ⟨hs_Ioo.1, hs_Ioo.2.trans hsmin_Ioo.2⟩ hvr'
      exact not_lt.mpr hbounds.1 hs_Ioo.2
  have hadj_q_vl : IsLineAdjacent 𝒜 L_q q v_last := by
    refine ⟨hq_ne_vl, hq_vert, mem_vertices_evtVert R S tlast, ?_⟩
    let p₁ := subPath (R.C.arc (S.eSort iq)) hsmax_Ioo.2
    let γ₁ := p₁.symm.map R.continuous_Φ
    have hsrc : R.Φ (R.C.arc (S.eSort iq) 1) = q := by
      rw [(R.C.arc (S.eSort iq)).target, (R.Φ_param_eq_iff _ _).mpr (Or.inr rfl), hq_eq]
    have htgt : R.Φ (R.C.arc (S.eSort iq) smax) = v_last := by
      rw [hsmax_eq]
    refine ⟨γ₁.cast hsrc.symm htgt.symm, ?_, ?_⟩
    · rintro _ ⟨r, rfl⟩
      have hmem : p₁ (unitInterval.symm r) ∈ Set.range p₁ := ⟨unitInterval.symm r, rfl⟩
      rw [range_subPath] at hmem
      obtain ⟨s, -, hs⟩ := hmem
      change R.Φ (p₁ (unitInterval.symm r)) ∈ L_q
      rw [← hs]
      exact h_arc_sub_Lq s
    · intro r hr hvr
      let r' := unitInterval.symm r
      have hr' : r' ∈ Ioo (0 : I) 1 :=
        ⟨show (0 : ℝ) < 1 - r from sub_pos.mpr hr.2,
          show 1 - (r : ℝ) < 1 from by linarith [show (0 : ℝ) < r from hr.1]⟩
      have hmem : p₁ r' ∈ Set.range p₁ := ⟨r', rfl⟩
      rw [range_subPath] at hmem
      obtain ⟨s, hsIcc, hs_eq⟩ := hmem
      have hp_inj := subPath_injective (R.C.arc_injective (S.eSort iq)) hsmax_Ioo.2
      have hss : s ≠ smax := fun h ↦
        hr'.1.ne' (hp_inj (hs_eq.symm.trans ((congrArg (R.C.arc (S.eSort iq)) h).trans
          p₁.source.symm)))
      have hs1 : s ≠ 1 := fun h ↦
        hr'.2.ne (hp_inj (hs_eq.symm.trans ((congrArg (R.C.arc (S.eSort iq)) h).trans
          p₁.target.symm)))
      have hs_Ioo : s ∈ Ioo smax (1 : I) :=
        ⟨lt_of_le_of_ne hsIcc.1 (Ne.symm hss), lt_of_le_of_ne hsIcc.2 hs1⟩
      have hvr' : R.Φ (R.C.arc (S.eSort iq) s) ∈ vertices 𝒜 := by
        change R.Φ (p₁ r') ∈ vertices 𝒜 at hvr
        rwa [← hs_eq] at hvr
      have hbounds := hverts_iq s ⟨hsmax_Ioo.1.trans hs_Ioo.1, hs_Ioo.2⟩ hvr'
      exact not_lt.mpr hbounds.2 hs_Ioo.1
  have hne_L₀ : ∀ k : Fin (𝒜.ncard - 1), (R.eL (S.eSort k).castSucc).val ≠ L₀ := fun k h ↦
    Fin.castSucc_ne_last (S.eSort k)
      (R.eL.injective (Subtype.ext (h.trans (congrArg Subtype.val R.eL_last.symm))))
  have hne_wire : ∀ k₁ k₂ : Fin (𝒜.ncard - 1), k₁ ≠ k₂ →
      (R.eL (S.eSort k₁).castSucc).val ≠ (R.eL (S.eSort k₂).castSucc).val := fun k₁ k₂ hne h ↦
    hne (S.eSort.injective (Fin.castSucc_injective _ (R.eL.injective (Subtype.ext h))))
  have hmem_bnd : ∀ k : Fin (𝒜.ncard - 1),
      R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort k))) : ℂ) ∈ (R.eL
          (S.eSort k).castSucc).val := by
    intro k
    have hm := (R.hinc (.inr ⟨R.C.angle (S.eSort k), S.eSort k, rfl⟩)
      (S.eSort k).castSucc).mp ((R.C.memVertex_inr_castSucc _ _).mpr rfl)
    rwa [R.Φ_eV_inr] at hm
  refine ⟨v_first, v_last, v_prev, v_next, a₁, a₃, c₁, c₃,
    hvf_ne_vl, mem_vertices_evtVert R S t₀, mem_vertices_evtVert R S tlast,
    hiq_L ▸ ((R.Φ_arc_char (S.eSort iq) _).mp ((S.inEvent_iff t₀ iq).mp hiq_in_t₀)).2,
    hiq_L ▸ ((R.Φ_arc_char (S.eSort iq) _).mp ((S.inEvent_iff tlast iq).mp hiq_in_tl)).2,
    by rw [multiplicity_affine_eq_event_size R S t₀, hsz3_t₀]; omega,
    by rw [multiplicity_affine_eq_event_size R S tlast, hsz3_tl]; omega,
    hadj_q_vf, hadj_q_vl, hadj_Lq, hvp_ne_vn,
    hq_eq ▸ isLineAdjacent_symm (isLineAdjacent_boundary_of_no_between R hang_a1_q hno_a1_q),
    hq_eq ▸ isLineAdjacent_boundary_of_no_between R hang_q_a3 hno_q_a3,
    (R.eL _).property, (R.eL _).property, (R.eL _).property, (R.eL _).property,
    hne_L₀ ia1, hiq_L ▸ hne_wire ia1 iq (fun h ↦ hang_a1_q.ne (by rw [h])),
    hne_L₀ ia3, hiq_L ▸ hne_wire ia3 iq (fun h ↦ hang_q_a3.ne' (by rw [h])),
    hne_wire ia1 ia3 (fun h ↦ (hang_a1_q.trans hang_q_a3).ne (by rw [h])),
    hne_L₀ ic1, hiq_L ▸ hne_wire ic1 iq (fun h ↦ hang_c1_q.ne (by rw [h])),
    hne_L₀ ic3, hiq_L ▸ hne_wire ic3 iq (fun h ↦ hang_q_c3.ne' (by rw [h])),
    hne_wire ic1 ic3 (fun h ↦ (hang_c1_q.trans hang_q_c3).ne (by rw [h])),
    ((R.Φ_arc_char (S.eSort ia1) _).mp ((S.inEvent_iff t₀ ia1).mp hia1_in)).2,
    ((R.Φ_arc_char (S.eSort ia3) _).mp ((S.inEvent_iff t₀ ia3).mp hia3_in)).2,
    ((R.Φ_arc_char (S.eSort ic1) _).mp ((S.inEvent_iff tlast ic1).mp hic1_in)).2,
    ((R.Φ_arc_char (S.eSort ic3) _).mp ((S.inEvent_iff tlast ic3).mp hic3_in)).2,
    hmem_bnd ia1,
    show v_prev ∈ c₁ from by
      change R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort ia1))) : ℂ) ∈ _
      rw [← hang_c1_eq]; exact hmem_bnd ic1,
    hmem_bnd ia3,
    show v_next ∈ c₃ from by
      change R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort ia3))) : ℂ) ∈ _
      rw [← hang_c3_eq]; exact hmem_bnd ic3⟩

end BadLineStructure

end PaperLib.LineArrangement

end
