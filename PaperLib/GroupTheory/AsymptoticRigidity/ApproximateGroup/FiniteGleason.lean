module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.FiniteEscape

/-!
# Uniform Conjugation, Bilinear Commutator Contraction, and Finite Gleason Core

Building on the uniform escape-time lemma (`FiniteEscape.lean`), this module proves:

* `Group.LieSandwich.exists_gleasonNorm_conj_le`: uniform conjugation bound for `gleasonNorm` on
  bounded internal subsets projecting into compact subsets of `M.L`.
* `Group.LieSandwich.exists_gleasonNorm_commutator_le`: **Uniform Bilinear Commutator Contraction**
  `‖[g, h]‖_{B_n} ≤ C ‖g‖_{B_n} ‖h‖_{B_n}` on `S.B n × S.B n`.
* `Group.FiniteGleasonFrame`, `Group.gleasonZeroSubgroup`, `Group.gleasonBallSubgroup`,
  `Group.quotGleasonNorm`: bundled finite Gleason frame, small finite normal zero-norm core
  `H_n ⊆ S.B n`, nondegenerate quotient Gleason norm, algebraic power lower bound, and algebraic
  telescoping commutator estimate.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology BigOperators

namespace Group

/-! ### Uniform Conjugation Bound and Bilinear Commutator Contraction -/

section UniformConjAndComm

/-- **Theorem B (Uniform Conjugation Bound)**: if `K_int*` projects into a compact subset `K_L` of
`M.L`, then `gleasonNorm (S.B n) (k * g * k⁻¹) ≤ C * gleasonNorm (S.B n) g` uniformly a.e. -/
theorem LieSandwich.exists_gleasonNorm_conj_le {seq : ApproxSeq} {M : LieQuotient seq}
    (S : LieSandwich M) {δ : ℝ} (hδpos : 0 < δ)
    (hδ : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ L : List (seq.G n), (L.map (escapeNorm (S.B n))).sum < δ → L.prod ∈ S.B n)
    {K_L : Set M.L} (hKLc : IsCompact K_L) {K_int : ∀ n, Set (seq.G n)}
    (hK_out : ∀ g : UltraGroup seq.G, g ∈ ultraSet K_int →
      ∃ (hg_bd : g ∈ seq.boundedSubgroup) (hg_G₀ : seq.proj ⟨g, hg_bd⟩ ∈ M.G₀),
        M.projL ⟨⟨g, hg_bd⟩, hg_G₀⟩ ∈ K_L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ k ∈ K_int n, ∀ g : seq.G n,
        gleasonNorm (S.B n) (k * g * k⁻¹) ≤ C * gleasonNorm (S.B n) g := by
  classical
  obtain ⟨W_L, hW_Lo, h1W_L, -, hKW⟩ :=
    exists_open_symm_nhds_one_conj_subset hKLc (interior_mem_nhds.mpr S.Uin_mem_nhds)
  obtain ⟨C_W, hC_Wc, hC_Wnhds, -, hC_Wsub⟩ :=
    exists_compact_symm_nhds_one_subset (hW_Lo.mem_nhds h1W_L)
  obtain ⟨W_int, -, hW_in, hW_out⟩ := M.exists_internal_nhd_sandwich hC_Wc hW_Lo hC_Wsub
  have hconj_sub : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ k ∈ K_int n, ∀ w ∈ W_int n, k * w * k⁻¹ ∈ S.B n := by
    by_contra hnot
    have hneg : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∃ k ∈ K_int n, ∃ w ∈ W_int n, k * w * k⁻¹ ∉ S.B n :=
      (Ultrafilter.eventually_not.mpr hnot).mono fun n hn ↦ by push Not at hn; exact hn
    let kn : ∀ n, seq.G n := fun n ↦
      if h : ∃ k ∈ K_int n, ∃ w ∈ W_int n, k * w * k⁻¹ ∉ S.B n then h.choose else 1
    let wn : ∀ n, seq.G n := fun n ↦
      if h : ∃ k ∈ K_int n, ∃ w ∈ W_int n, k * w * k⁻¹ ∉ S.B n
      then h.choose_spec.2.choose else 1
    have hkn : UltraGroup.mk kn ∈ ultraSet K_int :=
      hneg.mono fun n h ↦ by simp only [kn, dite_eq_left h]; exact h.choose_spec.1
    have hwn : UltraGroup.mk wn ∈ ultraSet W_int :=
      hneg.mono fun n h ↦ by simp only [wn, dite_eq_left h]; exact h.choose_spec.2.choose_spec.1
    have hnotB : ∀ᶠ n in (ultraFilter : Filter ℕ), kn n * wn n * (kn n)⁻¹ ∉ S.B n :=
      hneg.mono fun n h ↦ by
        simp only [kn, wn, dite_eq_left h]; exact h.choose_spec.2.choose_spec.2
    obtain ⟨hk_bd, hk_G₀, hkKL⟩ := hK_out (UltraGroup.mk kn) hkn
    obtain ⟨hw_bd, hw_G₀, hwWL⟩ := hW_out (UltraGroup.mk wn) hwn
    let gk : M.liftSubgroup := ⟨⟨UltraGroup.mk kn, hk_bd⟩, hk_G₀⟩
    let gw : M.liftSubgroup := ⟨⟨UltraGroup.mk wn, hw_bd⟩, hw_G₀⟩
    have hmem : (gk * gw * gk⁻¹).val.val ∈ ultraSet S.B := by
      refine S.mem_ultraSet_B_of_mem_Uin (gk * gw * gk⁻¹) ?_
      rw [map_mul, map_mul, map_inv]
      exact interior_subset (hKW _ hkKL _ hwWL)
    have hmem_ev : ∀ᶠ n in (ultraFilter : Filter ℕ), kn n * wn n * (kn n)⁻¹ ∈ S.B n := hmem
    obtain ⟨n, hm, hnm⟩ := (hmem_ev.and hnotB).exists
    exact hnm hm
  obtain ⟨C₀, hC₀1, hC₀⟩ := S.exists_escapeNorm_le_mul hC_Wnhds hW_in
  have h1W : ∀ᶠ n in (ultraFilter : Filter ℕ), (1 : seq.G n) ∈ W_int n :=
    hW_in 1 (by rw [map_one]; exact mem_of_mem_nhds hC_Wnhds)
  refine ⟨max 1 (C₀ * (2 / δ)), le_max_left _ _,
    (S.B_props.and (hδ.and (hconj_sub.and (hC₀.and h1W)))).mono
      fun n ⟨⟨_, h1B, _⟩, hδn, hsubn, hC₀n, h1Wn⟩ k hk g ↦ ?_⟩
  calc gleasonNorm (S.B n) (k * g * k⁻¹)
      ≤ escapeNorm (S.B n) (k * g * k⁻¹) := gleasonNorm_le_escapeNorm (S.B n) _
    _ ≤ escapeNorm (W_int n) g := escapeNorm_conj_le h1Wn (hsubn k hk) g
    _ ≤ C₀ * escapeNorm (S.B n) g := hC₀n g
    _ ≤ C₀ * ((2 / δ) * gleasonNorm (S.B n) g) :=
        mul_le_mul_of_nonneg_left (escapeNorm_le_mul_gleasonNorm h1B hδpos hδn g) (by linarith)
    _ = (C₀ * (2 / δ)) * gleasonNorm (S.B n) g := by ring
    _ ≤ max 1 (C₀ * (2 / δ)) * gleasonNorm (S.B n) g :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (gleasonNorm_nonneg (S.B n) g)

/-- **Theorem C (Uniform Bilinear Commutator Contraction)**: for every symmetric internal sandwich
`S : LieSandwich M` satisfying the variable-size escape bound `hδ`, there exists `C > 0` such that
`gleasonNorm (S.B n) (g * h * g⁻¹ * h⁻¹) ≤ C * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h`
for all `g, h ∈ S.B n`, `ultraFilter`-a.e. -/
theorem LieSandwich.exists_gleasonNorm_commutator_le {seq : ApproxSeq} {M : LieQuotient seq}
    (S : LieSandwich M) {δ : ℝ} (hδpos : 0 < δ)
    (hδ : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ L : List (seq.G n), (L.map (escapeNorm (S.B n))).sum < δ → L.prod ∈ S.B n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ g ∈ S.B n, ∀ h ∈ S.B n,
        gleasonNorm (S.B n) (g * h * g⁻¹ * h⁻¹) ≤
          C * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h := by
  classical
  obtain ⟨Kφ, φ_L, hKφc, hKφsub, hφLc, hφL01, hφL1, hφL0⟩ :=
    exists_continuous_bump_nhds_one (interior_mem_nhds.mpr S.Uin_mem_nhds)
  obtain ⟨φ, c₀, hc₀pos, hφ01, hφ_supp, hφ_equi, hφ_conv_pos⟩ :=
    S.exists_lower_pos_conv_bump hKφc hKφsub hφLc hφL01 hφL1 hφL0
  obtain ⟨C₂, hC₂pos, hC₂⟩ := S.doubling 2
  obtain ⟨C₃, hC₃pos, hC₃⟩ := S.doubling 3
  let r : ℝ := δ / 2
  have hrpos : 0 < r := by positivity
  let f : ∀ n, seq.G n → ℝ := fun n ↦ gleasonBump (S.B n) r (φ n)
  let Ψ : ∀ n, seq.G n → ℝ := fun n ↦ finRightConv (S.finPow 3 n) ((S.B n).ncard : ℝ) (f n) (f n)
  have hf_props : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (∀ x, 0 ≤ f n x ∧ f n x ≤ 1) ∧ (∀ x, φ n x ≤ f n x) ∧
      (∀ x, x ∉ S.B n ^ 2 → f n x = 0) ∧
      (∀ g x, |f n (g⁻¹ * x) - f n x| ≤ gleasonNorm (S.B n) g / r) := by
    refine (S.B_props.and (hδ.and hφ_supp)).mono fun n ⟨⟨_, _, hBinv⟩, hδn, hφs⟩ ↦
      ⟨fun x ↦ ⟨gleasonBump_nonneg hrpos (hφ01 n) x, gleasonBump_le_one hrpos (hφ01 n) x⟩,
        fun x ↦ le_gleasonBump hrpos (hφ01 n) x,
        fun x hx ↦ gleasonBump_eq_zero_of_not_mem hrpos (hφ01 n)
          (fun y hy ↦ mem_of_gleasonNorm_lt hδn (lt_trans hy (by dsimp [r]; linarith)))
          hφs (by rwa [← sq]),
        fun g x ↦ gleasonBump_left_lipschitz hBinv hrpos (hφ01 n) g x⟩
  have hΨ_bdd : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, |Ψ n x| ≤ C₂ := by
    refine (S.B_props.and (hf_props.and hC₂)).mono
      fun n ⟨⟨hBf, h1B, _⟩, ⟨hf01, _, hfs, _⟩, hC2n⟩ x ↦ ?_
    have hBpos : (0 : ℝ) < ((S.B n).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hBf).mpr ⟨1, h1B⟩
    have hΨ_eq : Ψ n x = finRightConv (S.finPow 2 n) ((S.B n).ncard : ℝ) (f n) (f n) x :=
      (finRightConv_congr_support (S.finPow_subset hBf h1B (by decide : 2 ≤ 3)) _
        (fun y hy ↦ hfs y (by rwa [S.finPow_coe hBf] at hy)) _ x).symm
    rw [hΨ_eq]
    have hle := abs_finRightConv_le (S.finPow 2 n) hBpos zero_le_one
      (fun y _ ↦ by rw [abs_of_nonneg (hf01 y).1]; exact (hf01 y).2)
      (fun z ↦ by rw [abs_of_nonneg (hf01 z).1]; exact (hf01 z).2) x
    rw [one_mul, one_mul, S.finPow_card hBf] at hle
    exact hle.trans ((div_le_iff₀ hBpos).mpr hC2n)
  have hΨ_supp : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, x ∉ S.B n ^ 4 → Ψ n x = 0 :=
    hf_props.mono fun n ⟨_, _, hfs, _⟩ x hx ↦
      finRightConv_eq_zero_of_not_mem _ _ hfs hfs (by rwa [← pow_add])
  have hΨ_equi : ∀ ε : ℝ, 0 < ε → ∃ (W : Set M.L) (Z : ∀ n, Set (seq.G n)),
      W ∈ 𝓝 (1 : M.L) ∧ (∀ g : M.liftSubgroup, M.projL g ∈ W → g.val.val ∈ ultraSet Z) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, ∀ z ∈ Z n,
        |Ψ n (x * z) - Ψ n x| ≤ ε) := fun ε hε ↦ by
    obtain ⟨W, Z, hW, hZin, hZbd⟩ := hφ_equi (ε / C₂) (by positivity)
    refine ⟨W, Z, hW, hZin, (S.B_props.and (hf_props.and (hC₂.and hZbd))).mono
      fun n ⟨⟨hBf, h1B, _⟩, ⟨hf01, _, hfs, _⟩, hC2n, hZn⟩ x z hz ↦ ?_⟩
    have hBpos : (0 : ℝ) < ((S.B n).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hBf).mpr ⟨1, h1B⟩
    have hsub := S.finPow_subset hBf h1B (by decide : 2 ≤ 3)
    have hfs' : ∀ y, y ∉ ((S.finPow 2 n : Finset (seq.G n)) : Set (seq.G n)) → f n y = 0 :=
      fun y hy ↦ hfs y (by rwa [S.finPow_coe hBf] at hy)
    have h1 : Ψ n (x * z) = finRightConv (S.finPow 2 n) ((S.B n).ncard : ℝ) (f n) (f n) (x * z) :=
      (finRightConv_congr_support hsub _ hfs' _ _).symm
    have h2 : Ψ n x = finRightConv (S.finPow 2 n) ((S.B n).ncard : ℝ) (f n) (f n) x :=
      (finRightConv_congr_support hsub _ hfs' _ _).symm
    rw [h1, h2]
    have hfle : ∀ y, |f n (y * z) - f n y| ≤ ε / C₂ := fun y ↦
      gleasonBump_right_sub_le hrpos (hφ01 n) (by positivity) (fun w ↦ hZn w z hz) y
    have hle := abs_finRightConv_right_sub_le (S.finPow 2 n) hBpos zero_le_one
      (fun y _ ↦ by rw [abs_of_nonneg (hf01 y).1]; exact (hf01 y).2) hfle x
    rw [one_mul, S.finPow_card hBf] at hle
    calc _ ≤ (ε / C₂) * (((S.B n ^ 2).ncard : ℝ) / ((S.B n).ncard : ℝ)) := hle
      _ ≤ (ε / C₂) * C₂ :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hBpos).mpr hC2n) (by positivity)
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hC₂pos)
  obtain ⟨Ψ_lim, -, -, hΨlim_supp, hΨlim_conv⟩ :=
    M.exists_limit_of_right_equicont (S.mem_Uout_pow_of_mem_ultraSet_B_pow 4) hΨ_bdd hΨ_supp hΨ_equi
  have hΨlim1_pos : 0 < Ψ_lim 1 := by
    have hge : ∀ᶠ n in (ultraFilter : Filter ℕ), c₀ ≤ Ψ n 1 := by
      refine (S.B_props.and (hf_props.and hφ_conv_pos)).mono
        fun n ⟨⟨hBf, h1B, _⟩, ⟨hf01, hφlef, _, _⟩, hpos⟩ ↦ ?_
      have hBpos : (0 : ℝ) < ((S.B n).ncard : ℝ) := by
        exact_mod_cast (Set.ncard_pos hBf).mpr ⟨1, h1B⟩
      have hBsub3 : S.B n ⊆ ((S.finPow 3 n : Finset (seq.G n)) : Set (seq.G n)) := by
        rw [S.finPow_coe hBf]
        simpa [pow_one] using Set.pow_subset_pow_right h1B (by decide : 1 ≤ 3)
      have hstep1 := hpos (S.finPow 3 n) hBsub3
      have hstep2 : finRightConv (S.finPow 3 n) ((S.B n).ncard : ℝ) (φ n) (φ n) 1 ≤ Ψ n 1 :=
        finRightConv_mono (S.finPow 3 n) hBpos (fun y _ ↦ hφlef y) (fun z ↦ hφlef z)
          (fun z ↦ (hφ01 n z).1) (fun y _ ↦ (hf01 y).1) 1
      exact hstep1.trans hstep2
    have hlim1 := hΨlim_conv 1 (fun _ ↦ 1) rfl
    rw [map_one] at hlim1
    exact lt_of_lt_of_le hc₀pos (ge_of_tendsto hlim1 hge)
  have hstab_bot : leftStabilizer Ψ_lim = ⊥ := by
    have hinv := leftStabilizer_subset_inv (ne_of_gt hΨlim1_pos) hΨlim_supp
    rw [S.inv_Uout_pow 4] at hinv
    exact M.D.nss1 _ (hinv.trans (S.Uout_pow_subset_U₀ (by decide : 4 ≤ 8)))
  -- Uniform lower bound `c_Ψ > 0` for `leftTransNorm (Ψ n)` on `(S.B n ^ 2) \ S.B n`.
  have hcΨ_ex : ∃ c_Ψ : ℝ, 0 < c_Ψ ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ z ∈ S.B n ^ 2, z ∉ S.B n → c_Ψ ≤ leftTransNorm (Ψ n) z := by
    by_contra hnot
    have hP : ∀ k : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∃ z ∈ S.B n ^ 2, z ∉ S.B n ∧ leftTransNorm (Ψ n) z < 1 / ((k + 1 : ℕ) : ℝ) := fun k ↦ by
      have h := Ultrafilter.eventually_not.mpr fun hg ↦
        hnot ⟨1 / ((k + 1 : ℕ) : ℝ), by positivity, hg⟩
      exact h.mono fun n hn ↦ by push Not at hn; exact hn
    obtain ⟨d, hd_ge, hd_P⟩ := exists_ultraFilter_diag hP
    let zn : ∀ n, seq.G n := fun n ↦
      if h : ∃ z ∈ S.B n ^ 2, z ∉ S.B n ∧ leftTransNorm (Ψ n) z < 1 / ((d n + 1 : ℕ) : ℝ)
      then h.choose else 1
    have hzn2 : UltraGroup.mk zn ∈ ultraSet (fun n ↦ S.B n ^ 2) :=
      hd_P.mono fun n h ↦ by simp only [zn, dite_eq_left h]; exact h.choose_spec.1
    have hzn_not : ∀ᶠ n in (ultraFilter : Filter ℕ), zn n ∉ S.B n :=
      hd_P.mono fun n h ↦ by simp only [zn, dite_eq_left h]; exact h.choose_spec.2.1
    have hzn_lt : ∀ᶠ n in (ultraFilter : Filter ℕ),
        leftTransNorm (Ψ n) (zn n) < 1 / ((d n + 1 : ℕ) : ℝ) :=
      hd_P.mono fun n h ↦ by simp only [zn, dite_eq_left h]; exact h.choose_spec.2.2
    obtain ⟨hz_bd, hz_G₀, -⟩ := S.mem_Uout_pow_of_mem_ultraSet_B_pow 2 _ hzn2
    let gz : M.liftSubgroup := ⟨⟨UltraGroup.mk zn, hz_bd⟩, hz_G₀⟩
    have hgz_ne1 : M.projL gz ≠ 1 := fun h1 ↦ by
      have hm : gz.val.val ∈ ultraSet S.B :=
        S.mem_ultraSet_B_of_mem_Uin gz (h1 ▸ mem_of_mem_nhds S.Uin_mem_nhds)
      obtain ⟨n, hB, hnotB⟩ := (hm.and hzn_not).exists
      exact hnotB hB
    have hstab : M.projL gz ∈ leftStabilizer Ψ_lim := fun y ↦ by
      obtain ⟨gy, hgy⟩ := M.projL_surjective y
      obtain ⟨xy, hxy⟩ := UltraGroup.mk_surjective gy.val.val
      refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have hdiff_ev : ∀ᶠ n in (ultraFilter : Filter ℕ),
          |Ψ n ((zn n)⁻¹ * xy n) - Ψ n (xy n)| ≤ ε := by
        refine (hΨ_bdd.and ((hd_ge k).and hzn_lt)).mono fun n ⟨hΨb, hdk, hlt⟩ ↦ ?_
        have hdk_pos : (0 : ℝ) < ((d n + 1 : ℕ) : ℝ) := by positivity
        have hinv : 1 / ((d n + 1 : ℕ) : ℝ) < ε := by
          rw [div_lt_iff₀ hdk_pos]
          have h1 : 1 < ε * (k : ℝ) := by have := (div_lt_iff₀ hε).mp hk; linarith
          have h2 : (k : ℝ) ≤ ((d n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hdk
          nlinarith
        exact le_of_lt (lt_of_le_of_lt (abs_left_translate_sub_le hΨb (zn n) (xy n))
          (lt_trans hlt hinv))
      have hlim1 := hΨlim_conv (gz⁻¹ * gy) (fun n ↦ (zn n)⁻¹ * xy n) (by
        change (UltraGroup.mk zn)⁻¹ * UltraGroup.mk xy = gz.val.val⁻¹ * gy.val.val; rw [hxy])
      rw [map_mul, map_inv, hgy] at hlim1
      have hlim2 := hΨlim_conv gy xy hxy
      rw [hgy] at hlim2
      exact le_of_tendsto ((hlim1.sub hlim2).abs) hdiff_ev
    exact hgz_ne1 (Subgroup.mem_bot.mp (hstab_bot ▸ hstab))
  obtain ⟨c_Ψ, hcΨ_pos, hcΨ⟩ := hcΨ_ex
  -- Conjugation bounds on `S.B n ^ 3` and `S.B n`.
  obtain ⟨C_K, hCK1, hCK⟩ := S.exists_gleasonNorm_conj_le hδpos hδ
    ((S.isCompact_Uout.mul S.isCompact_Uout).mul S.isCompact_Uout)
    (fun g hg ↦ by
      obtain ⟨h1, h2, hm⟩ := S.mem_Uout_pow_of_mem_ultraSet_B_pow 3 g hg
      exact ⟨h1, h2, by simpa [pow_succ, pow_one] using hm⟩)
  obtain ⟨C_B, hCB1, hCB⟩ := S.exists_gleasonNorm_conj_le hδpos hδ
    S.isCompact_Uout S.mem_Uout_of_mem_ultraSet_B
  -- Double-difference bound, operator commutator identity, and small/large norm split.
  let C_2 : ℝ := 2 * ((C_K * C₃) / (r * r))
  let C_final : ℝ := max (C_2 / c_Ψ) ((C_B + 1) * 5 / δ) + 1
  have hCfinal_pos : 0 < C_final := by positivity
  refine ⟨C_final, hCfinal_pos,
    (S.B_props.and (hδ.and (hf_props.and (hΨ_bdd.and (hC₃.and (hcΨ.and (hCK.and hCB))))))).mono
      fun n ⟨⟨hBf, h1B, hBinv⟩, hδn, ⟨_, _, hfs, hflip⟩, hΨb, hC3n, hcΨn, hCKn, hCBn⟩
        g hg h hh ↦ ?_⟩
  have hBpos : (0 : ℝ) < ((S.B n).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hBf).mpr ⟨1, h1B⟩
  have hsub := S.finPow_subset hBf h1B (by decide : 2 ≤ 3)
  have hfs' : ∀ y, y ∉ ((S.finPow 2 n : Finset (seq.G n)) : Set (seq.G n)) → f n y = 0 :=
    fun y hy ↦ hfs y (by rwa [S.finPow_coe hBf] at hy)
  have hdouble : ∀ a ∈ S.B n, ∀ b x : seq.G n,
      |(Ψ n (a⁻¹ * (b⁻¹ * x)) - Ψ n (b⁻¹ * x)) - (Ψ n (a⁻¹ * x) - Ψ n x)| ≤
        ((C_K * C₃) / (r * r)) * gleasonNorm (S.B n) a * gleasonNorm (S.B n) b := fun a ha b x ↦ by
    have hdiff : ∀ z : seq.G n, Ψ n (a⁻¹ * z) - Ψ n z =
        (1 / ((S.B n).ncard : ℝ)) *
          ∑ y ∈ S.finPow 3 n, (f n (a⁻¹ * y) - f n y) * f n (y⁻¹ * z) := fun z ↦ by
      dsimp only [Ψ]
      rw [finRightConv_left_translate _ hfs' _ hsub (fun y hy ↦ S.finPow_mul_mem hBf ha hy) z,
        finRightConv_sub_left]
      rfl
    have hDeq : (Ψ n (a⁻¹ * (b⁻¹ * x)) - Ψ n (b⁻¹ * x)) - (Ψ n (a⁻¹ * x) - Ψ n x) =
        (1 / ((S.B n).ncard : ℝ)) * ∑ y ∈ S.finPow 3 n,
          (f n (a⁻¹ * y) - f n y) * (f n (y⁻¹ * (b⁻¹ * x)) - f n (y⁻¹ * x)) := by
      rw [hdiff (b⁻¹ * x), hdiff x, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hDeq, abs_mul, abs_of_pos (one_div_pos.mpr hBpos)]
    let Bv : ℝ := (gleasonNorm (S.B n) a / r) * (C_K * gleasonNorm (S.B n) b / r)
    have hsum : |∑ y ∈ S.finPow 3 n,
        (f n (a⁻¹ * y) - f n y) * (f n (y⁻¹ * (b⁻¹ * x)) - f n (y⁻¹ * x))| ≤
        ((S.finPow 3 n).card : ℝ) * Bv := by
      calc _ ≤ ∑ y ∈ S.finPow 3 n,
              |(f n (a⁻¹ * y) - f n y) * (f n (y⁻¹ * (b⁻¹ * x)) - f n (y⁻¹ * x))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ S.finPow 3 n, Bv := Finset.sum_le_sum fun y hy ↦ by
            rw [abs_mul]
            have h1 := hflip a y
            have hy3 : y ∈ S.B n ^ 3 := by rwa [← S.finPow_coe hBf]
            have hyinv3 : y⁻¹ ∈ S.B n ^ 3 := by
              have hinv3 : (S.B n ^ 3)⁻¹ = S.B n ^ 3 := by rw [← inv_pow, hBinv]
              rw [← hinv3]; exact Set.inv_mem_inv.mpr hy3
            have hconj_eq : y⁻¹ * (b⁻¹ * x) = (y⁻¹ * b * y)⁻¹ * (y⁻¹ * x) := by
              simp [mul_inv_rev, mul_assoc]
            have h2 : |f n (y⁻¹ * (b⁻¹ * x)) - f n (y⁻¹ * x)| ≤
                C_K * gleasonNorm (S.B n) b / r := by
              rw [hconj_eq]
              have hlip := hflip (y⁻¹ * b * y) (y⁻¹ * x)
              have hcj : gleasonNorm (S.B n) (y⁻¹ * b * y) ≤ C_K * gleasonNorm (S.B n) b := by
                simpa using hCKn y⁻¹ hyinv3 b
              exact hlip.trans (div_le_div_of_nonneg_right hcj (le_of_lt hrpos))
            exact mul_le_mul h1 h2 (abs_nonneg _)
              (div_nonneg (gleasonNorm_nonneg _ _) (le_of_lt hrpos))
        _ = ((S.finPow 3 n).card : ℝ) * Bv := by simp
    rw [S.finPow_card hBf] at hsum
    have hBv_nn : 0 ≤ Bv := by
      dsimp [Bv]
      exact mul_nonneg (div_nonneg (gleasonNorm_nonneg _ _) (le_of_lt hrpos))
        (div_nonneg (mul_nonneg (by linarith) (gleasonNorm_nonneg _ _)) (le_of_lt hrpos))
    calc (1 / ((S.B n).ncard : ℝ)) * _
        ≤ (1 / ((S.B n).ncard : ℝ)) * (((S.B n ^ 3).ncard : ℝ) * Bv) :=
          mul_le_mul_of_nonneg_left hsum (le_of_lt (one_div_pos.mpr hBpos))
      _ = (((S.B n ^ 3).ncard : ℝ) / ((S.B n).ncard : ℝ)) * Bv := by ring
      _ ≤ C₃ * Bv := mul_le_mul_of_nonneg_right ((div_le_iff₀ hBpos).mpr hC3n) hBv_nn
      _ = ((C_K * C₃) / (r * r)) * gleasonNorm (S.B n) a * gleasonNorm (S.B n) b := by
          dsimp [Bv]; ring
  have hcomm_osc : leftTransNorm (Ψ n) (g * h * g⁻¹ * h⁻¹) ≤
      C_2 * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h := by
    refine leftTransNorm_le fun x ↦ ?_
    have hginv : g⁻¹ ∈ S.B n := by rw [← hBinv]; exact Set.inv_mem_inv.mpr hg
    have hhinv : h⁻¹ ∈ S.B n := by rw [← hBinv]; exact Set.inv_mem_inv.mpr hh
    let z : seq.G n := h⁻¹ * g⁻¹ * x
    have hid : Ψ n ((g * h * g⁻¹ * h⁻¹)⁻¹ * x) - Ψ n x =
        ((Ψ n (h * (g * z)) - Ψ n (g * z)) - (Ψ n (h * z) - Ψ n z)) -
          ((Ψ n (g * (h * z)) - Ψ n (h * z)) - (Ψ n (g * z) - Ψ n z)) := by
      have h1 : h * (g * z) = (g * h * g⁻¹ * h⁻¹)⁻¹ * x := by
        dsimp [z]; simp [mul_inv_rev, mul_assoc]
      have h2 : g * (h * z) = x := by dsimp [z]; simp [mul_assoc]
      rw [h1, h2]; ring
    rw [hid]
    have hd1 := hdouble h⁻¹ hhinv g⁻¹ z
    have hd2 := hdouble g⁻¹ hginv h⁻¹ z
    simp only [inv_inv, gleasonNorm_inv hBinv] at hd1 hd2
    calc _ ≤ |(Ψ n (h * (g * z)) - Ψ n (g * z)) - (Ψ n (h * z) - Ψ n z)| +
            |(Ψ n (g * (h * z)) - Ψ n (h * z)) - (Ψ n (g * z) - Ψ n z)| := abs_sub _ _
      _ ≤ ((C_K * C₃) / (r * r)) * gleasonNorm (S.B n) h * gleasonNorm (S.B n) g +
            ((C_K * C₃) / (r * r)) * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h :=
          add_le_add hd1 hd2
      _ = C_2 * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h := by dsimp [C_2]; ring
  by_cases hsmall : gleasonNorm (S.B n) g < δ / 5 ∧ gleasonNorm (S.B n) h < δ / 5
  · let c : seq.G n := g * h * g⁻¹ * h⁻¹
    rcases eq_or_lt_of_le (escapeNorm_nonneg (S.B n) c) with hc0 | hcpos
    · have hgn0 : gleasonNorm (S.B n) c = 0 := le_antisymm
        (by rw [hc0]; exact gleasonNorm_le_escapeNorm (S.B n) c) (gleasonNorm_nonneg _ _)
      change gleasonNorm (S.B n) c ≤ C_final * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h
      rw [hgn0]
      exact mul_nonneg (mul_nonneg (le_of_lt hCfinal_pos) (gleasonNorm_nonneg _ _))
        (gleasonNorm_nonneg _ _)
    · have hcB : c ∈ S.B n := by
        refine mem_of_gleasonNorm_lt hδn ?_
        have h1 := gleasonNorm_mul_le (S.B n) (g * h * g⁻¹) h⁻¹
        have h2 := gleasonNorm_mul_le (S.B n) (g * h) g⁻¹
        have h3 := gleasonNorm_mul_le (S.B n) g h
        rw [gleasonNorm_inv hBinv] at h1 h2
        linarith [hsmall.1, hsmall.2]
      obtain ⟨N, hNge1, hNeq, hNnot, hNprev⟩ := exists_escapeTime_of_escapeNorm_pos h1B hcpos
      have hNmem2 : c ^ N ∈ S.B n ^ 2 := by
        have hpeq : c ^ N = c ^ (N - 1) * c := by rw [← pow_succ, Nat.sub_add_cancel hNge1]
        rw [hpeq, sq]
        exact ⟨c ^ (N - 1), hNprev, c, hcB, rfl⟩
      have hNosc_ge : c_Ψ ≤ leftTransNorm (Ψ n) (c ^ N) := hcΨn (c ^ N) hNmem2 hNnot
      have hNosc_le : leftTransNorm (Ψ n) (c ^ N) ≤ (N : ℝ) * leftTransNorm (Ψ n) c := by
        clear hNge1 hNeq hNnot hNprev hNmem2 hNosc_ge
        induction N with
        | zero => simp [leftTransNorm_one]
        | succ k ih =>
          rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
          exact (leftTransNorm_mul_le hΨb (c ^ k) c).trans (add_le_add ih le_rfl)
      have hNposR : (0 : ℝ) < (N : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hNge1
      have hinv_le : (1 : ℝ) / (N : ℝ) ≤
          (C_2 / c_Ψ) * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h := by
        have h1 : c_Ψ ≤ (N : ℝ) * (C_2 * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h) :=
          hNosc_ge.trans (hNosc_le.trans
            (mul_le_mul_of_nonneg_left hcomm_osc (le_of_lt hNposR)))
        rw [div_le_iff₀ hNposR]
        have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hcΨ_pos)
        rw [div_self (ne_of_gt hcΨ_pos)] at h2
        linarith [show C_2 / c_Ψ * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h * (N : ℝ) =
          ((N : ℝ) * (C_2 * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h)) / c_Ψ by ring]
      calc gleasonNorm (S.B n) c ≤ escapeNorm (S.B n) c := gleasonNorm_le_escapeNorm (S.B n) c
        _ = (1 : ℝ) / (N : ℝ) := hNeq
        _ ≤ (C_2 / c_Ψ) * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h := hinv_le
        _ ≤ C_final * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h := by
            have hC : C_2 / c_Ψ ≤ C_final := by
              dsimp [C_final]; linarith [le_max_left (C_2 / c_Ψ) ((C_B + 1) * 5 / δ)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC (gleasonNorm_nonneg _ _)) (gleasonNorm_nonneg _ _)
  · rw [not_and_or] at hsmall
    have hC : (C_B + 1) * 5 / δ ≤ C_final := by
      dsimp [C_final]; linarith [le_max_right (C_2 / c_Ψ) ((C_B + 1) * 5 / δ)]
    rcases hsmall with hgbig | hhbig
    · push Not at hgbig
      have hle1 : gleasonNorm (S.B n) (g * h * g⁻¹ * h⁻¹) ≤ (C_B + 1) * gleasonNorm (S.B n) h := by
        have h1 := gleasonNorm_mul_le (S.B n) (g * h * g⁻¹) h⁻¹
        rw [gleasonNorm_inv hBinv] at h1
        linarith [hCBn g hg h]
      have hfac : (1 : ℝ) ≤ (5 / δ) * gleasonNorm (S.B n) g := by
        have := mul_le_mul_of_nonneg_left hgbig (by positivity : (0 : ℝ) ≤ 5 / δ)
        have hcancel : (5 / δ) * (δ / 5) = 1 := by field_simp [ne_of_gt hδpos]
        linarith
      calc gleasonNorm (S.B n) (g * h * g⁻¹ * h⁻¹)
          ≤ (C_B + 1) * gleasonNorm (S.B n) h := hle1
        _ = ((C_B + 1) * 1) * gleasonNorm (S.B n) h := by ring
        _ ≤ ((C_B + 1) * ((5 / δ) * gleasonNorm (S.B n) g)) * gleasonNorm (S.B n) h :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac (by linarith)) (gleasonNorm_nonneg _ _)
        _ = ((C_B + 1) * 5 / δ) * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h := by ring
        _ ≤ C_final * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC (gleasonNorm_nonneg _ _)) (gleasonNorm_nonneg _ _)
    · push Not at hhbig
      have hle1 : gleasonNorm (S.B n) (g * h * g⁻¹ * h⁻¹) ≤ (C_B + 1) * gleasonNorm (S.B n) g := by
        have heq : g * h * g⁻¹ * h⁻¹ = g * (h * g⁻¹ * h⁻¹) := by simp [mul_assoc]
        rw [heq]
        have h1 := gleasonNorm_mul_le (S.B n) g (h * g⁻¹ * h⁻¹)
        have h2 := hCBn h hh g⁻¹
        rw [gleasonNorm_inv hBinv] at h2
        linarith
      have hfac : (1 : ℝ) ≤ (5 / δ) * gleasonNorm (S.B n) h := by
        have := mul_le_mul_of_nonneg_left hhbig (by positivity : (0 : ℝ) ≤ 5 / δ)
        have hcancel : (5 / δ) * (δ / 5) = 1 := by field_simp [ne_of_gt hδpos]
        linarith
      calc gleasonNorm (S.B n) (g * h * g⁻¹ * h⁻¹)
          ≤ (C_B + 1) * gleasonNorm (S.B n) g := hle1
        _ = ((C_B + 1) * gleasonNorm (S.B n) g) * 1 := by ring
        _ ≤ ((C_B + 1) * gleasonNorm (S.B n) g) * ((5 / δ) * gleasonNorm (S.B n) h) :=
            mul_le_mul_of_nonneg_left hfac (mul_nonneg (by linarith) (gleasonNorm_nonneg _ _))
        _ = ((C_B + 1) * 5 / δ) * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h := by ring
        _ ≤ C_final * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC (gleasonNorm_nonneg _ _)) (gleasonNorm_nonneg _ _)

end UniformConjAndComm

/-! ### Bundled Finite Gleason Frame, Small Normal Core, and Quotient Norm -/

section FiniteGleasonFrame

/-- Bundled uniform finite Gleason metric frame on a symmetric sandwich `S : LieSandwich M`. -/
structure FiniteGleasonFrame {seq : ApproxSeq} {M : LieQuotient seq} (S : LieSandwich M) where
  /-- Uniform variable-size escape threshold `δ > 0`. -/
  δ : ℝ
  /-- Uniform conjugation constant `cConj ≥ 1` on `S.B n`. -/
  cConj : ℝ
  /-- Uniform bilinear commutator contraction constant `cComm > 0` on `S.B n × S.B n`. -/
  cComm : ℝ
  /-- Positivity of `δ`. -/
  δ_pos : 0 < δ
  /-- `1 ≤ cConj`. -/
  cConj_ge_one : 1 ≤ cConj
  /-- Positivity of `cComm`. -/
  cComm_pos : 0 < cComm
  /-- Uniform variable-size escape-time bound on `S.B n`. -/
  escape_sum : ∀ᶠ n in (ultraFilter : Filter ℕ),
    ∀ L : List (seq.G n), (L.map (escapeNorm (S.B n))).sum < δ → L.prod ∈ S.B n
  /-- Uniform conjugation bound on `S.B n`. -/
  conj_le : ∀ᶠ n in (ultraFilter : Filter ℕ),
    ∀ k ∈ S.B n, ∀ g : seq.G n, gleasonNorm (S.B n) (k * g * k⁻¹) ≤ cConj * gleasonNorm (S.B n) g
  /-- Uniform bilinear commutator contraction on `S.B n × S.B n`. -/
  comm_le : ∀ᶠ n in (ultraFilter : Filter ℕ),
    ∀ g ∈ S.B n, ∀ h ∈ S.B n,
      gleasonNorm (S.B n) (g * h * g⁻¹ * h⁻¹) ≤
        cComm * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h

/-- Every symmetric internal sandwich `S : LieSandwich M` carries a `FiniteGleasonFrame S`. -/
theorem LieSandwich.exists_finiteGleasonFrame {seq : ApproxSeq} {M : LieQuotient seq}
    (S : LieSandwich M) : Nonempty (FiniteGleasonFrame S) := by
  obtain ⟨δ, hδpos, hδ⟩ := S.exists_escape_sum_bound
  obtain ⟨cConj, hcConj1, hconj⟩ :=
    S.exists_gleasonNorm_conj_le hδpos hδ S.isCompact_Uout S.mem_Uout_of_mem_ultraSet_B
  obtain ⟨cComm, hcComm_pos, hcomm⟩ := S.exists_gleasonNorm_commutator_le hδpos hδ
  exact ⟨⟨δ, cConj, cComm, hδpos, hcConj1, hcComm_pos, hδ, hconj, hcomm⟩⟩

section AlgebraicCore

variable {G : Type*} [Group G]

/-- The zero-norm subgroup `{g : G | gleasonNorm B g = 0}` associated to a symmetric set `B`. -/
def gleasonZeroSubgroup (B : Set G) (hBinv : B⁻¹ = B) : Subgroup G where
  carrier := {g : G | gleasonNorm B g = 0}
  one_mem' := gleasonNorm_one B
  mul_mem' {a b} ha hb := le_antisymm
    ((gleasonNorm_mul_le B a b).trans (by rw [ha, hb, add_zero])) (gleasonNorm_nonneg B _)
  inv_mem' {a} ha := by change gleasonNorm B a⁻¹ = 0; rw [gleasonNorm_inv hBinv, ha]

@[simp] theorem mem_gleasonZeroSubgroup_iff {B : Set G} {hBinv : B⁻¹ = B} {g : G} :
    g ∈ gleasonZeroSubgroup B hBinv ↔ gleasonNorm B g = 0 := Iff.rfl

theorem gleasonZeroSubgroup_subset {B : Set G} {hBinv : B⁻¹ = B} {δ : ℝ} (hδpos : 0 < δ)
    (hδ : ∀ L : List G, (L.map (escapeNorm B)).sum < δ → L.prod ∈ B) :
    (gleasonZeroSubgroup B hBinv : Set G) ⊆ B := fun _ hg ↦
  mem_of_gleasonNorm_lt hδ (by simpa [mem_gleasonZeroSubgroup_iff.mp hg] using hδpos)

theorem gleasonNorm_mul_zero_right {B : Set G} {hBinv : B⁻¹ = B} {g h : G}
    (hh : h ∈ gleasonZeroSubgroup B hBinv) : gleasonNorm B (g * h) = gleasonNorm B g := by
  have hh0 : gleasonNorm B h = 0 := hh
  apply le_antisymm
  · linarith [gleasonNorm_mul_le B g h]
  · have h1 := gleasonNorm_mul_le B (g * h) h⁻¹
    rw [mul_inv_cancel_right, gleasonNorm_inv hBinv, hh0, add_zero] at h1
    exact h1

theorem gleasonNorm_mul_zero_left {B : Set G} {hBinv : B⁻¹ = B} {g h : G}
    (hh : h ∈ gleasonZeroSubgroup B hBinv) : gleasonNorm B (h * g) = gleasonNorm B g := by
  have hh0 : gleasonNorm B h = 0 := hh
  apply le_antisymm
  · linarith [gleasonNorm_mul_le B h g]
  · have h1 := gleasonNorm_mul_le B h⁻¹ (h * g)
    rw [inv_mul_cancel_left, gleasonNorm_inv hBinv, hh0, zero_add] at h1
    exact h1

/-- Open Gleason ball `{g : G | gleasonNorm B g < ρ}`. -/
def gleasonBall (B : Set G) (ρ : ℝ) : Set G := {g : G | gleasonNorm B g < ρ}

/-- Subgroup generated by the Gleason ball of radius `ρ`. -/
def gleasonBallSubgroup (B : Set G) (ρ : ℝ) : Subgroup G :=
  Subgroup.closure (gleasonBall B ρ)

/-- The zero-norm subgroup viewed inside `gleasonBallSubgroup B ρ`. -/
def gleasonCoreIn (B : Set G) (hBinv : B⁻¹ = B) (ρ : ℝ) : Subgroup (gleasonBallSubgroup B ρ) :=
  (gleasonZeroSubgroup B hBinv).subgroupOf (gleasonBallSubgroup B ρ)

theorem gleasonZeroSubgroup_le_ballSubgroup {B : Set G} {hBinv : B⁻¹ = B} {ρ : ℝ} (hρ : 0 < ρ) :
    gleasonZeroSubgroup B hBinv ≤ gleasonBallSubgroup B ρ := fun _ hg ↦
  Subgroup.subset_closure (by
    change gleasonNorm B _ < ρ; rw [mem_gleasonZeroSubgroup_iff.mp hg]; exact hρ)

/-- Under a uniform conjugation bound on `B` and `ρ ≤ δ`, `gleasonCoreIn B hBinv ρ` is normal
in `gleasonBallSubgroup B ρ`. -/
theorem normal_gleasonCoreIn {B : Set G} {hBinv : B⁻¹ = B} {δ C ρ : ℝ}
    (hρδ : ρ ≤ δ)
    (hδ : ∀ L : List G, (L.map (escapeNorm B)).sum < δ → L.prod ∈ B)
    (hconj : ∀ k ∈ B, ∀ g : G, gleasonNorm B (k * g * k⁻¹) ≤ C * gleasonNorm B g) :
    (gleasonCoreIn B hBinv ρ).Normal := by
  have hconjB : ∀ k ∈ B, ∀ h ∈ gleasonZeroSubgroup B hBinv,
      k * h * k⁻¹ ∈ gleasonZeroSubgroup B hBinv := fun k hk h hh ↦
    le_antisymm ((hconj k hk h).trans (by rw [mem_gleasonZeroSubgroup_iff.mp hh, mul_zero]))
      (gleasonNorm_nonneg B _)
  have hsub : gleasonBallSubgroup B ρ ≤
      Subgroup.normalizer (gleasonZeroSubgroup B hBinv : Set G) := by
    rw [gleasonBallSubgroup, Subgroup.closure_le]
    intro k hk
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    intro h
    have hkB : k ∈ B := mem_of_gleasonNorm_lt hδ (lt_of_lt_of_le hk hρδ)
    have hkinvB : k⁻¹ ∈ B := by rw [← hBinv]; exact Set.inv_mem_inv.mpr hkB
    constructor
    · intro hh
      exact hconjB k hkB h hh
    · intro hh
      have h1 := hconjB k⁻¹ hkinvB (k * h * k⁻¹) hh
      simpa [mul_assoc] using h1
  refine ⟨fun n hn g ↦ ?_⟩
  exact (Subgroup.mem_normalizer_iff.mp (hsub g.property) n.val).mp hn

/-- Quotient Gleason norm on `gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ`. -/
noncomputable def quotGleasonNorm (B : Set G) (hBinv : B⁻¹ = B) (ρ : ℝ)
    (q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) : ℝ :=
  Quotient.liftOn' q (fun g ↦ gleasonNorm B g.val) fun g₁ g₂ hrel ↦ by
    have hmem : (g₁.val)⁻¹ * g₂.val ∈ gleasonZeroSubgroup B hBinv :=
      Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)
    have heq : g₂.val = g₁.val * ((g₁.val)⁻¹ * g₂.val) := (mul_inv_cancel_left g₁.val g₂.val).symm
    calc gleasonNorm B g₁.val = gleasonNorm B (g₁.val * ((g₁.val)⁻¹ * g₂.val)) :=
          (gleasonNorm_mul_zero_right hmem).symm
      _ = gleasonNorm B g₂.val := by rw [← heq]

@[simp] theorem quotGleasonNorm_mk {B : Set G} {hBinv : B⁻¹ = B} {ρ : ℝ}
    (g : gleasonBallSubgroup B ρ) :
    quotGleasonNorm B hBinv ρ (QuotientGroup.mk g) = gleasonNorm B g.val := rfl

theorem quotGleasonNorm_nonneg {B : Set G} {hBinv : B⁻¹ = B} {ρ : ℝ}
    (q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) :
    0 ≤ quotGleasonNorm B hBinv ρ q :=
  Quotient.inductionOn q fun g ↦ gleasonNorm_nonneg B g.val

theorem quotGleasonNorm_one {B : Set G} {hBinv : B⁻¹ = B} {ρ : ℝ}
    [(gleasonCoreIn B hBinv ρ).Normal] :
    quotGleasonNorm B hBinv ρ 1 = 0 :=
  gleasonNorm_one B

theorem quotGleasonNorm_inv {B : Set G} {hBinv : B⁻¹ = B} {ρ : ℝ}
    [(gleasonCoreIn B hBinv ρ).Normal]
    (q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) :
    quotGleasonNorm B hBinv ρ q⁻¹ = quotGleasonNorm B hBinv ρ q :=
  Quotient.inductionOn q fun g ↦ gleasonNorm_inv hBinv g.val

theorem quotGleasonNorm_mul_le {B : Set G} {hBinv : B⁻¹ = B} {ρ : ℝ}
    [(gleasonCoreIn B hBinv ρ).Normal]
    (q₁ q₂ : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) :
    quotGleasonNorm B hBinv ρ (q₁ * q₂) ≤
      quotGleasonNorm B hBinv ρ q₁ + quotGleasonNorm B hBinv ρ q₂ :=
  Quotient.inductionOn₂ q₁ q₂ fun g₁ g₂ ↦ gleasonNorm_mul_le B g₁.val g₂.val

theorem quotGleasonNorm_pow_le {B : Set G} {hBinv : B⁻¹ = B} {ρ : ℝ}
    [(gleasonCoreIn B hBinv ρ).Normal]
    (q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) (k : ℕ) :
    quotGleasonNorm B hBinv ρ (q ^ k) ≤ (k : ℝ) * quotGleasonNorm B hBinv ρ q :=
  Quotient.inductionOn q fun g ↦ by
    change quotGleasonNorm B hBinv ρ (QuotientGroup.mk (g ^ k)) ≤ _
    rw [quotGleasonNorm_mk, quotGleasonNorm_mk]
    simpa using gleasonNorm_pow_le B g.val k

theorem quotGleasonNorm_zpow_le {B : Set G} {hBinv : B⁻¹ = B} {ρ : ℝ}
    [(gleasonCoreIn B hBinv ρ).Normal]
    (q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) (k : ℤ) :
    quotGleasonNorm B hBinv ρ (q ^ k) ≤ |(k : ℝ)| * quotGleasonNorm B hBinv ρ q :=
  Quotient.inductionOn q fun g ↦ by
    change quotGleasonNorm B hBinv ρ (QuotientGroup.mk (g ^ k)) ≤ _
    rw [quotGleasonNorm_mk, quotGleasonNorm_mk]
    simpa using gleasonNorm_zpow_le hBinv g.val k

theorem quotGleasonNorm_eq_zero_iff {B : Set G} {hBinv : B⁻¹ = B} {ρ : ℝ}
    [(gleasonCoreIn B hBinv ρ).Normal]
    (q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) :
    quotGleasonNorm B hBinv ρ q = 0 ↔ q = 1 :=
  Quotient.inductionOn q fun g ↦ by
    rw [quotGleasonNorm_mk, QuotientGroup.eq_one_iff]
    rfl

/-- **Algebraic Linear Lower Bound on Small Powers**: purely algebraic version of
`GleasonFrame.gleasonNorm_pow_ge` requiring zero topology or NSS. -/
theorem gleasonNorm_pow_ge_of_escape_sum {B : Set G} (h1B : (1 : G) ∈ B) {δ : ℝ}
    (hδ : ∀ L : List G, (L.map (escapeNorm B)).sum < δ → L.prod ∈ B) {z : G} {k : ℕ}
    (hk : (k : ℝ) * gleasonNorm B z ≤ δ / 2) :
    (δ / 2) * (k : ℝ) * gleasonNorm B z ≤ gleasonNorm B (z ^ k) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [gleasonNorm_one]
  set r : ℝ := gleasonNorm B z
  have hrnn : 0 ≤ r := gleasonNorm_nonneg B z
  by_cases hr0 : r = 0
  · simp [hr0, gleasonNorm_nonneg]
  have hrpos : 0 < r := lt_of_le_of_ne hrnn (Ne.symm hr0)
  have hesc_pos : 0 < escapeNorm B z := lt_of_lt_of_le hrpos (gleasonNorm_le_escapeNorm B z)
  obtain ⟨N, -, hesc_eq, hNnot, -⟩ := exists_escapeTime_of_escapeNorm_pos h1B hesc_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := one_div_pos.mp (hesc_eq ▸ hesc_pos)
  have hNr_le : (N : ℝ) * r ≤ 1 := by
    have h1 : r ≤ 1 / (N : ℝ) := hesc_eq ▸ gleasonNorm_le_escapeNorm B z
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hNpos)
    rwa [mul_one_div_cancel (ne_of_gt hNpos)] at h2
  have hδ_le : δ ≤ gleasonNorm B (z ^ N) := by
    by_contra hlt
    exact hNnot (mem_of_gleasonNorm_lt hδ (lt_of_not_ge hlt))
  let q : ℕ := N / k
  let rem : ℕ := N % k
  have hdiv : k * q + rem = N := Nat.div_add_mod N k
  have hrem_lt : rem < k := Nat.mod_lt N (Nat.pos_of_ne_zero hk0)
  have hpow : z ^ N = (z ^ k) ^ q * z ^ rem := by rw [← pow_mul, ← pow_add, hdiv]
  have htri : gleasonNorm B (z ^ N) ≤ (q : ℝ) * gleasonNorm B (z ^ k) + (rem : ℝ) * r := by
    rw [hpow]
    exact (gleasonNorm_mul_le B _ _).trans
      (add_le_add (gleasonNorm_pow_le B _ q) (gleasonNorm_pow_le B z rem))
  have hrem_le : (rem : ℝ) * r ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hrem_lt) hrnn).trans hk
  have hq_ge : δ / 2 ≤ (q : ℝ) * gleasonNorm B (z ^ k) := by linarith
  have hkr_nn : 0 ≤ (k : ℝ) * r := mul_nonneg (Nat.cast_nonneg k) hrnn
  have hqkr_le : (q : ℝ) * ((k : ℝ) * r) ≤ 1 := by
    have hkq_le : ((k * q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le.intro hdiv
    calc (q : ℝ) * ((k : ℝ) * r) = ((k * q : ℕ) : ℝ) * r := by push_cast; ring
      _ ≤ (N : ℝ) * r := mul_le_mul_of_nonneg_right hkq_le hrnn
      _ ≤ 1 := hNr_le
  calc (δ / 2) * (k : ℝ) * r = (δ / 2) * ((k : ℝ) * r) := by ring
    _ ≤ ((q : ℝ) * gleasonNorm B (z ^ k)) * ((k : ℝ) * r) := mul_le_mul_of_nonneg_right hq_ge hkr_nn
    _ = ((q : ℝ) * ((k : ℝ) * r)) * gleasonNorm B (z ^ k) := by ring
    _ ≤ 1 * gleasonNorm B (z ^ k) := mul_le_mul_of_nonneg_right hqkr_le (gleasonNorm_nonneg B _)
    _ = gleasonNorm B (z ^ k) := one_mul _

/-- Algebraic telescoping comparison of `u ^ N * (v ^ N)⁻¹` with `u * v⁻¹`. -/
theorem gleasonNorm_pow_mul_inv_pow_le {B : Set G} {C : ℝ} (hC : 0 ≤ C)
    (hconj : ∀ k ∈ B, ∀ g : G, gleasonNorm B (k * g * k⁻¹) ≤ C * gleasonNorm B g)
    {u v : G} {N : ℕ} (hu : ∀ j : ℕ, j < N → u ^ j ∈ B) :
    gleasonNorm B (u ^ N * (v ^ N)⁻¹) ≤ (N : ℝ) * C * gleasonNorm B (u * v⁻¹) := by
  induction N with
  | zero => simp [gleasonNorm_one]
  | succ N ih =>
    have hmul : u ^ (N + 1) * (v ^ (N + 1))⁻¹ =
        (u ^ N * (u * v⁻¹) * (u ^ N)⁻¹) * (u ^ N * (v ^ N)⁻¹) := by
      rw [pow_succ, pow_succ]; group
    rw [hmul, Nat.cast_succ]
    have h1 := gleasonNorm_mul_le B (u ^ N * (u * v⁻¹) * (u ^ N)⁻¹) (u ^ N * (v ^ N)⁻¹)
    have h2 := hconj (u ^ N) (hu N (Nat.lt_succ_self N)) (u * v⁻¹)
    have h3 := ih fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)
    have hnn : 0 ≤ C * gleasonNorm B (u * v⁻¹) := mul_nonneg hC (gleasonNorm_nonneg B _)
    linarith

/-- Algebraic telescoping commutator bound comparing `(a * b) ^ M` with `a ^ M * b ^ M`. -/
theorem gleasonNorm_mul_pow_mul_inv_pow_mul_pow_le {B : Set G} {cConj cComm : ℝ}
    (hConj : 0 ≤ cConj) (hComm : 0 ≤ cComm)
    (hconj : ∀ k ∈ B, ∀ g : G, gleasonNorm B (k * g * k⁻¹) ≤ cConj * gleasonNorm B g)
    (hcomm : ∀ g ∈ B, ∀ h ∈ B,
      gleasonNorm B (g * h * g⁻¹ * h⁻¹) ≤ cComm * gleasonNorm B g * gleasonNorm B h)
    {a b : G} {M : ℕ} (ha : ∀ j : ℕ, j ≤ M → a ^ j ∈ B)
    (hb : ∀ j : ℕ, j ≤ M → b ^ j ∈ B) :
    gleasonNorm B ((a * b) ^ M * (a ^ M * b ^ M)⁻¹) ≤
      (M : ℝ) ^ 2 * cConj * cComm * gleasonNorm B a * gleasonNorm B b := by
  let x : ℕ → G := fun j ↦ a ^ j * b ^ j * (a * b) ^ (M - j)
  have hstep : ∀ k : ℕ, k ≤ M →
      gleasonNorm B (x 0 * (x k)⁻¹) ≤
        (k : ℝ) * (M : ℝ) * cConj * cComm * gleasonNorm B a * gleasonNorm B b := by
    intro k hk
    induction k with
    | zero => simp [gleasonNorm_one]
    | succ k ih =>
      have hkM : k ≤ M := Nat.le_of_succ_le hk
      have hsub : M - k = (M - (k + 1)) + 1 := by omega
      have hlink : x k * (x (k + 1))⁻¹ = a ^ k * (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) * (a ^ k)⁻¹ := by
        dsimp [x]; rw [hsub, pow_succ', pow_succ, pow_succ]; group
      have hmul : x 0 * (x (k + 1))⁻¹ = (x 0 * (x k)⁻¹) * (x k * (x (k + 1))⁻¹) := by group
      rw [hmul, Nat.cast_succ]
      have htri := gleasonNorm_mul_le B (x 0 * (x k)⁻¹) (x k * (x (k + 1))⁻¹)
      have ha1 : a ∈ B := by simpa using ha 1 (by omega)
      have hlink_bd : gleasonNorm B (x k * (x (k + 1))⁻¹) ≤
          (M : ℝ) * cConj * cComm * gleasonNorm B a * gleasonNorm B b := by
        rw [hlink]
        calc gleasonNorm B (a ^ k * (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) * (a ^ k)⁻¹)
            ≤ cConj * gleasonNorm B (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) := hconj _ (ha k hkM) _
          _ ≤ cConj * (cComm * gleasonNorm B (b ^ k) * gleasonNorm B a) :=
              mul_le_mul_of_nonneg_left (hcomm _ (hb k hkM) a ha1) hConj
          _ ≤ cConj * (cComm * ((k : ℝ) * gleasonNorm B b) * gleasonNorm B a) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (gleasonNorm_pow_le B b k) hComm)
                  (gleasonNorm_nonneg B a)) hConj
          _ = (k : ℝ) * (cConj * cComm * gleasonNorm B a * gleasonNorm B b) := by ring
          _ ≤ (M : ℝ) * (cConj * cComm * gleasonNorm B a * gleasonNorm B b) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hkM)
                (mul_nonneg (mul_nonneg (mul_nonneg hConj hComm) (gleasonNorm_nonneg B a))
                  (gleasonNorm_nonneg B b))
          _ = (M : ℝ) * cConj * cComm * gleasonNorm B a * gleasonNorm B b := by ring
      linarith [ih hkM]
  have hM := hstep M le_rfl
  have hx0 : x 0 = (a * b) ^ M := by simp [x]
  have hxM : x M = a ^ M * b ^ M := by simp [x]
  rw [hx0, hxM] at hM
  simpa [sq] using hM

end AlgebraicCore

end FiniteGleasonFrame

end Group
