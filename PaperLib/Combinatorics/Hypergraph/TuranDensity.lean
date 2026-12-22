module

public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference

/-!
# Hypergraph Turán Numbers, Katona–Nemetz–Simonovits Limit, and Turán Densities

General theory of Turán numbers and Turán densities for finite `r`-uniform hypergraphs over
`TauCeti.UniformHypergraph`, extending `IsFree`, `freeHypergraphs`, `turanNumber`, and
`turanDensity` from `PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference`:

1. **Family Turán API**: edge-count bounds on `Fin n` and arbitrary finite types, attainment,
   binomial upper bounds, and family antitonicity.
2. **Katona–Nemetz–Simonovits (1964) limit theorem**: step monotonicity of `ex(n, ℱ) / n.choose r`
   via `sum_card_edges_induce_powersetCard`, convergence to `turanDensity r ℱ`, the falling
   factorial limit `tendsto_factorial_mul_choose_div_pow`, and the power-normalized limit.
3. **Single-hypergraph Turán quantities and active-core reduction**: `singletonFamily`,
   `singleTuranNumber`, `singleTuranDensity`, embedding monotonicity, isomorphism invariance,
   isolated-vertex deletion (`activeVertices`, `activeCore`), and the asymptotic upper-bound
   criterion `singleTuranDensity_le_of_eventually_embeds`.
4. **Non-monochromatic `k`-partite hypergraphs**: `nonMonoPartite`, pigeonhole clique-freeness,
   balanced edge counts, and the lower bound `1 - 1 / k ^ (r - 1) ≤ π(K_s^{(r)})`.
5. **Non-vacuity and separation witnesses**: concrete zero and positive Turán density witnesses in
   uniformities `2` and `3`.

## Main declarations

- `TauCeti.UniformHypergraph.card_edges_le_turanNumber`, `card_edges_le_turanNumber_of_fintype`,
  `exists_isFree_card_edges_eq_turanNumber`, `turanNumber_le_choose`, `turanNumber_mono_family`,
  `turanDensity_le_one`, `turanDensity_mono_family`
- `TauCeti.UniformHypergraph.turanNumber_div_choose_succ_le`,
  `antitoneOn_turanNumber_div_choose`, `tendsto_turanNumber_div_choose_turanDensity`,
  `tendsto_factorial_mul_choose_div_pow`, `tendsto_factorial_mul_turanNumber_div_pow_turanDensity`
- `TauCeti.UniformHypergraph.singletonFamily`, `isFree_singletonFamily_iff`, `singleTuranNumber`,
  `singleTuranDensity`, `singleTuranNumber_mono_of_embeds`, `singleTuranDensity_mono_of_embeds`,
  `singleTuranNumber_congr`, `singleTuranDensity_congr`, `activeVertices`, `activeCore`,
  `embeds_iff_activeCore_embeds_of_card_le`, `singleTuranNumber_activeCore_eq_of_le`,
  `singleTuranDensity_activeCore_eq`, `singleTuranDensity_le_of_eventually_embeds`
- `TauCeti.UniformHypergraph.nonMonoPartite`, `not_embeds_complete_nonMonoPartite`,
  `card_edges_nonMonoPartite_mul`, `one_sub_inv_pow_le_singleTuranDensity_complete`
- `TauCeti.UniformHypergraph.singleTuranNumber_complete_two_two_three`,
  `singleTuranDensity_complete_two_two`, `one_half_le_singleTuranDensity_complete_two_three`,
  `three_fourths_le_singleTuranDensity_complete_three_five`

## References

* Jozsef Solymosi, *Wickets in 3-uniform Hypergraphs*, arXiv:2305.01193 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Finset Filter

namespace TauCeti.UniformHypergraph

/-! ### Auxiliary embedding helpers -/

private lemma embeds_trans {r : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} {H : UniformHypergraph r W}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩; rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

private lemma isIso_comp_embeds {r : ℕ} {U V W : Type*} [DecidableEq W]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V} {H : UniformHypergraph r W}
    (hiso : F₁.IsIso F₂) (hemb : F₂.Embeds H) : F₁.Embeds H := by
  rcases isIso_iff.mp hiso with ⟨φ⟩; rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  refine embeds_iff.mpr ⟨f ∘ φ, isEmbed_iff.mpr ⟨hfinj.comp (EquivLike.injective φ),
    isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have himg : e.image (f ∘ φ) = (e.map φ.toEquiv.toEmbedding).image f := by
    ext w
    simp only [mem_image, Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding,
      Iso.coe_toEquiv]
    exact ⟨fun ⟨u, hu, hw⟩ ↦ ⟨φ u, ⟨u, hu, rfl⟩, hw⟩, fun ⟨_, ⟨u, hu, rfl⟩, hw⟩ ↦ ⟨u, hu, hw⟩⟩
  rw [himg]; exact (isHom_iff.mp hfhom) _ (φ.map_mem_edges_iff.mpr he)

private lemma isFree_of_embeds {r : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {H₁ : UniformHypergraph r V} {H₂ : UniformHypergraph r W}
    (h : H₂.IsFree ℱ) (hemb : H₁.Embeds H₂) : H₁.IsFree ℱ :=
  isFree_iff.mpr fun F hF hF₁ ↦ (isFree_iff.mp h) F hF (embeds_trans hF₁ hemb)

/-! ### Family Turán number and density API -/

section FamilyTuran

variable {r : ℕ} {V : Type*}

/-- Any `ℱ`-free `r`-uniform hypergraph on `Fin n` has at most `turanNumber r ℱ n` hyperedges. -/
theorem card_edges_le_turanNumber {n : ℕ} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {H : UniformHypergraph r (Fin n)} (hH : H.IsFree ℱ) : #H.edges ≤ turanNumber r ℱ n :=
  turanNumber_def r ℱ n ▸ Finset.le_sup (f := fun G : UniformHypergraph r (Fin n) ↦ #G.edges)
    (mem_freeHypergraphs_iff.mpr hH)

/-- Any `ℱ`-free `r`-uniform hypergraph on `V` has at most `turanNumber r ℱ |V|` hyperedges. -/
theorem card_edges_le_turanNumber_of_fintype [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {H : UniformHypergraph r V} (hH : H.IsFree ℱ) :
    #H.edges ≤ turanNumber r ℱ (Fintype.card V) := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [← card_edges_mapEquiv φ H]
  exact card_edges_le_turanNumber
    (isFree_of_embeds hH (H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.embeds)

/-- If `(empty r (Fin n)).IsFree ℱ`, some `ℱ`-free `H` on `Fin n` attains `turanNumber r ℱ n`. -/
theorem exists_isFree_card_edges_eq_turanNumber {n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hempty : (empty r (Fin n)).IsFree ℱ) :
    ∃ H : UniformHypergraph r (Fin n), H.IsFree ℱ ∧ #H.edges = turanNumber r ℱ n := by
  rcases Finset.exists_mem_eq_sup (freeHypergraphs r ℱ n)
    ⟨empty r (Fin n), mem_freeHypergraphs_iff.mpr hempty⟩ (fun G ↦ #G.edges) with ⟨H, hH, hEq⟩
  exact ⟨H, mem_freeHypergraphs_iff.mp hH, by rw [turanNumber_def, hEq]⟩

/-- The Turán number `turanNumber r ℱ n` never exceeds `n.choose r`. -/
theorem turanNumber_le_choose (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    turanNumber r ℱ n ≤ n.choose r := by
  rw [turanNumber_def]; exact Finset.sup_le fun G _ ↦ by simpa using G.card_edges_le

/-- Enlarging the forbidden family does not increase the Turán number. -/
theorem turanNumber_mono_family {ℱ₁ ℱ₂ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hsub : ℱ₁ ⊆ ℱ₂) (n : ℕ) : turanNumber r ℱ₂ n ≤ turanNumber r ℱ₁ n := by
  rw [turanNumber_def, turanNumber_def]
  exact Finset.sup_mono fun _ hG ↦ mem_freeHypergraphs_iff.mpr <|
    isFree_iff.mpr fun F hF ↦ (isFree_iff.mp (mem_freeHypergraphs_iff.mp hG)) F (hsub hF)

/-- The Turán density `turanDensity r ℱ` is at most `1`. -/
theorem turanDensity_le_one (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    turanDensity r ℱ ≤ 1 :=
  (turanDensity_le_turanNumber_div_choose ℱ le_rfl).trans <| by
    rw [Nat.choose_self, Nat.cast_one, div_one]
    exact_mod_cast (turanNumber_le_choose r ℱ r).trans_eq (Nat.choose_self r)

/-- Enlarging the forbidden family does not increase the Turán density. -/
theorem turanDensity_mono_family {ℱ₁ ℱ₂ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hsub : ℱ₁ ⊆ ℱ₂) : turanDensity r ℱ₂ ≤ turanDensity r ℱ₁ := by
  rw [turanDensity_def r ℱ₁]
  refine le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩ fun _ ⟨n, hrn, h⟩ ↦ h ▸ ?_
  exact (turanDensity_le_turanNumber_div_choose ℱ₂ hrn).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast turanNumber_mono_family hsub n) (by positivity))

end FamilyTuran

/-! ### Katona–Nemetz–Simonovits monotonicity and limit existence -/

section KatonaNemetzSimonovits

variable {r : ℕ}

private lemma subtype_image_val_eq {V : Type*} [DecidableEq V] {U f : Finset V} (hfU : f ⊆ U) :
    (f.subtype (· ∈ U)).image Subtype.val = f := by
  ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfU hx, hx⟩⟩

private def restrictToFinset {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (U : Finset V) : UniformHypergraph r ↥U where
  edges := (H.induce U).edges.image (Finset.subtype (· ∈ U))
  edge_card e he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩; rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rw [← card_image_of_injective _ Subtype.val_injective, subtype_image_val_eq hfU]
    exact H.edge_card f hfH

private lemma card_edges_restrictToFinset {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (U : Finset V) : #(restrictToFinset H U).edges = #(H.induce U).edges :=
  card_image_of_injOn fun _ h₁ _ h₂ hEq ↦ by
    rw [← subtype_image_val_eq (mem_induce_edges_iff.mp h₁).2,
      ← subtype_image_val_eq (mem_induce_edges_iff.mp h₂).2, hEq]

private lemma restrictToFinset_embeds {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (U : Finset V) : (restrictToFinset H U).Embeds H :=
  embeds_iff.mpr ⟨Subtype.val, isEmbed_iff.mpr ⟨Subtype.val_injective, isHom_iff.mpr fun _ he ↦ by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩; rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rwa [subtype_image_val_eq hfU]⟩⟩

private lemma succ_mul_choose_eq_choose_mul_sub {n r : ℕ} (hrn : r ≤ n) :
    (n + 1) * n.choose r = (n + 1).choose r * (n + 1 - r) := by
  refine Nat.eq_of_mul_eq_mul_right (show 0 < r.factorial * (n - r).factorial by positivity) ?_
  calc (n + 1) * n.choose r * (r.factorial * (n - r).factorial)
      = (n + 1) * (n.choose r * r.factorial * (n - r).factorial) := by ring
    _ = (n + 1).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hrn, Nat.factorial_succ]
    _ = (n + 1).choose r * r.factorial * (n + 1 - r).factorial :=
          (Nat.choose_mul_factorial_mul_factorial (show r ≤ n + 1 by omega)).symm
    _ = (n + 1).choose r * (n + 1 - r) * (r.factorial * (n - r).factorial) := by
          rw [show n + 1 - r = (n - r) + 1 by omega, Nat.factorial_succ]; ring

/-- **Katona–Nemetz–Simonovits step monotonicity**: for every `r ≤ n`, the normalized Turán density
`(turanNumber r ℱ n : ℝ) / (n.choose r : ℝ)` does not increase when passing from `n` to `n + 1`. -/
theorem turanNumber_div_choose_succ_le (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)))
    {n : ℕ} (hrn : r ≤ n) :
    (turanNumber r ℱ (n + 1) : ℝ) / ((n + 1).choose r : ℝ) ≤
      (turanNumber r ℱ n : ℝ) / (n.choose r : ℝ) := by
  by_cases hempty : (empty r (Fin (n + 1))).IsFree ℱ
  · rcases exists_isFree_card_edges_eq_turanNumber hempty with ⟨H, hHfree, hHcard⟩
    have havg := H.sum_card_edges_induce_powersetCard (univ : Finset (Fin (n + 1))) (m := n)
      hrn (by simp)
    have hsum_le : ∑ U ∈ (univ : Finset (Fin (n + 1))).powersetCard n, #(H.induce U).edges ≤
        (n + 1) * turanNumber r ℱ n := by
      calc ∑ U ∈ (univ : Finset (Fin (n + 1))).powersetCard n, #(H.induce U).edges
          ≤ ∑ _U ∈ (univ : Finset (Fin (n + 1))).powersetCard n, turanNumber r ℱ n :=
            sum_le_sum fun U hU ↦ by
              calc #(H.induce U).edges = #(restrictToFinset H U).edges :=
                    (card_edges_restrictToFinset H U).symm
                _ ≤ turanNumber r ℱ (Fintype.card ↥U) := card_edges_le_turanNumber_of_fintype
                    (isFree_of_embeds hHfree (restrictToFinset_embeds H U))
                _ = turanNumber r ℱ n := by rw [Fintype.card_coe, (mem_powersetCard.mp hU).2]
        _ = (n + 1) * turanNumber r ℱ n := by
            rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin,
              Nat.choose_succ_self_right, smul_eq_mul]
    have hnat_step : turanNumber r ℱ (n + 1) * (n + 1 - r) ≤ (n + 1) * turanNumber r ℱ n := by
      rw [← hHcard, ← induce_univ H,
        ← show (n + 1 - r).choose (n - r) = n + 1 - r by
          rw [show n + 1 - r = (n - r) + 1 by omega, Nat.choose_succ_self_right]]
      simpa [card_univ, Fintype.card_fin] using havg.symm.trans_le hsum_le
    have hnat_mul :
        turanNumber r ℱ (n + 1) * n.choose r ≤ turanNumber r ℱ n * (n + 1).choose r :=
      Nat.le_of_mul_le_mul_right (by
        calc turanNumber r ℱ (n + 1) * n.choose r * (n + 1 - r)
            = turanNumber r ℱ (n + 1) * (n + 1 - r) * n.choose r := by ring
          _ ≤ (n + 1) * turanNumber r ℱ n * n.choose r := Nat.mul_le_mul_right _ hnat_step
          _ = turanNumber r ℱ n * ((n + 1) * n.choose r) := by ring
          _ = turanNumber r ℱ n * (n + 1).choose r * (n + 1 - r) := by
              rw [succ_mul_choose_eq_choose_mul_sub hrn]; ring) (by omega)
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_pos hrn)]
    exact_mod_cast hnat_mul
  · have hzero : turanNumber r ℱ (n + 1) = 0 := by
      rw [turanNumber_def]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun G hG ↦
        absurd ((mem_freeHypergraphs_iff.mp hG).mono_edges (by simp)) hempty)
    rw [hzero, Nat.cast_zero, zero_div]; positivity

/-- The normalized Turán density `n ↦ (turanNumber r ℱ n : ℝ) / (n.choose r : ℝ)` is antitone on
`Set.Ici r`. -/
theorem antitoneOn_turanNumber_div_choose (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    AntitoneOn (fun n : ℕ ↦ (turanNumber r ℱ n : ℝ) / (n.choose r : ℝ)) (Set.Ici r) := by
  intro a ha b _ hab
  induction hab with
  | refl => exact le_rfl
  | @step m ham ih =>
      exact (turanNumber_div_choose_succ_le ℱ (ha.trans ham)).trans
        (ih (Set.mem_Ici.mpr (ha.trans ham)))

/-- **Katona–Nemetz–Simonovits (1964) limit existence**: the normalized Turán numbers
`(turanNumber r ℱ n : ℝ) / (n.choose r : ℝ)` converge to `turanDensity r ℱ` as `n → ∞`. -/
theorem tendsto_turanNumber_div_choose_turanDensity (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    Tendsto (fun n : ℕ ↦ (turanNumber r ℱ n : ℝ) / (n.choose r : ℝ))
      atTop (nhds (turanDensity r ℱ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hne : ((fun n : ℕ ↦ (turanNumber r ℱ n : ℝ) / (n.choose r : ℝ)) '' Set.Ici r).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩
  rcases exists_lt_of_csInf_lt hne (show sInf _ < turanDensity r ℱ + ε by
    rw [← turanDensity_def r ℱ]; linarith) with ⟨_, ⟨N, hN, rfl⟩, hNlt⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlo := turanDensity_le_turanNumber_div_choose ℱ (hN.trans hn)
  have hhi := antitoneOn_turanNumber_div_choose r ℱ hN (hN.trans hn) hn
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith

private lemma cast_descFactorial_eq_prod (r n : ℕ) (h : r ≤ n) :
    (n.descFactorial r : ℝ) = ∏ i ∈ range r, ((n : ℝ) - (i : ℝ)) := by
  induction r with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ih (by omega),
        Nat.cast_sub (by omega), mul_comm]

private lemma tendsto_prod_range_one_sub_div (r : ℕ) :
    Tendsto (fun n : ℕ ↦ ∏ i ∈ range r, (1 - (i : ℝ) / (n : ℝ))) atTop (nhds 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub
        (tendsto_const_nhds (x := (k : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hsub
      simpa [prod_range_succ] using ih.mul hsub

/-- Falling-factorial asymptotic: `(r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r → 1` as
`n → ∞`. -/
theorem tendsto_factorial_mul_choose_div_pow (r : ℕ) :
    Tendsto (fun n : ℕ ↦ (r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r) atTop (nhds 1) := by
  refine (tendsto_prod_range_one_sub_div r).congr' ?_
  filter_upwards [eventually_ge_atTop (max r 1)] with n hn
  have hrn : r ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc ∏ i ∈ range r, (1 - (i : ℝ) / (n : ℝ))
      = ∏ i ∈ range r, (((n : ℝ) - (i : ℝ)) / (n : ℝ)) :=
          prod_congr rfl fun i _ ↦ by rw [sub_div, div_self hn0]
    _ = (∏ i ∈ range r, ((n : ℝ) - (i : ℝ))) / (∏ _i ∈ range r, (n : ℝ)) := prod_div_distrib _ _
    _ = (n.descFactorial r : ℝ) / (n : ℝ) ^ r := by
          rw [cast_descFactorial_eq_prod r n hrn, prod_const, card_range]
    _ = (r.factorial : ℝ) * (n.choose r : ℝ) / (n : ℝ) ^ r := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- Power-normalized Katona–Nemetz–Simonovits limit:
`(r.factorial : ℝ) * (turanNumber r ℱ n : ℝ) / (n : ℝ) ^ r → turanDensity r ℱ` as `n → ∞`. -/
theorem tendsto_factorial_mul_turanNumber_div_pow_turanDensity (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    Tendsto (fun n : ℕ ↦ (r.factorial : ℝ) * (turanNumber r ℱ n : ℝ) / (n : ℝ) ^ r)
      atTop (nhds (turanDensity r ℱ)) := by
  have hmul :=
    (tendsto_turanNumber_div_choose_turanDensity r ℱ).mul (tendsto_factorial_mul_choose_div_pow r)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  have hc0 : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  field_simp [hc0]

end KatonaNemetzSimonovits

/-! ### Single-hypergraph Turán numbers, densities, and active-core reduction -/

section SingleTuran

variable {r : ℕ} {U V W : Type*} [Fintype V]

/-- The canonical forbidden family on finite cardinalities `Fin m` representing a single
`r`-uniform hypergraph `F` on a finite vertex type `V`: all hypergraphs on `Fin (Fintype.card V)`
isomorphic to `F`. -/
def singletonFamily (F : UniformHypergraph r V) : Set (Σ m : ℕ, UniformHypergraph r (Fin m)) :=
  {G | G.1 = Fintype.card V ∧ F.IsIso G.2}

/-- Definitional unfolding of `singletonFamily F`. -/
lemma singletonFamily_def (F : UniformHypergraph r V) :
    singletonFamily F = {G | G.1 = Fintype.card V ∧ F.IsIso G.2} := by rfl

/-- A hypergraph `H` is `(singletonFamily F)`-free iff `F` does not embed into `H`. -/
@[grind =] lemma isFree_singletonFamily_iff [DecidableEq W]
    {F : UniformHypergraph r V} {H : UniformHypergraph r W} :
    H.IsFree (singletonFamily F) ↔ ¬ F.Embeds H := by
  rw [isFree_iff]
  refine ⟨fun hfree hemb ↦ ?_, fun hnot G hG hGemb ↦ hnot (isIso_comp_embeds hG.2 hGemb)⟩
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  exact hfree ⟨Fintype.card V, F.mapEquiv φ⟩ ⟨rfl, isIso_iff.mpr ⟨F.isoMapEquiv φ⟩⟩
    (isIso_comp_embeds (isIso_iff.mpr ⟨(F.isoMapEquiv φ).symm⟩) hemb)

private lemma singletonFamily_congr [Fintype U] {F₁ : UniformHypergraph r U}
    {F₂ : UniformHypergraph r V} (h : F₁.IsIso F₂) : singletonFamily F₁ = singletonFamily F₂ := by
  rcases isIso_iff.mp h with ⟨φ⟩
  ext G; simp only [singletonFamily_def, Set.mem_ofPred_eq, Fintype.card_congr φ.toEquiv]
  exact ⟨fun ⟨hm, hG⟩ ↦ ⟨hm, h.symm.trans hG⟩, fun ⟨hm, hG⟩ ↦ ⟨hm, h.trans hG⟩⟩

/-- The **Turán number** `ex(n, F)` of a single `r`-uniform hypergraph `F` on a finite type `V`. -/
noncomputable def singleTuranNumber (F : UniformHypergraph r V) (n : ℕ) : ℕ :=
  turanNumber r (singletonFamily F) n

/-- Definitional unfolding of `singleTuranNumber F n`. -/
lemma singleTuranNumber_def (F : UniformHypergraph r V) (n : ℕ) :
    singleTuranNumber F n = turanNumber r (singletonFamily F) n := by rfl

/-- Any `F`-free `r`-uniform hypergraph on `Fin n` has at most `singleTuranNumber F n` edges. -/
theorem card_edges_le_singleTuranNumber {n : ℕ} {F : UniformHypergraph r V}
    {H : UniformHypergraph r (Fin n)} (hH : ¬ F.Embeds H) : #H.edges ≤ singleTuranNumber F n := by
  rw [singleTuranNumber_def]; exact card_edges_le_turanNumber (isFree_singletonFamily_iff.mpr hH)

/-- Any `F`-free `r`-uniform hypergraph on `W` has at most `singleTuranNumber F |W|` edges. -/
theorem card_edges_le_singleTuranNumber_of_fintype [Fintype W] [DecidableEq W]
    {F : UniformHypergraph r V} {H : UniformHypergraph r W} (hH : ¬ F.Embeds H) :
    #H.edges ≤ singleTuranNumber F (Fintype.card W) := by
  rw [singleTuranNumber_def]
  exact card_edges_le_turanNumber_of_fintype (isFree_singletonFamily_iff.mpr hH)

/-- If `¬ F.Embeds (empty r (Fin n))`, some `F`-free `H` on `Fin n` attains `singleTuranNumber`. -/
theorem exists_not_embeds_card_edges_eq_singleTuranNumber {n : ℕ}
    {F : UniformHypergraph r V} (hF : ¬ F.Embeds (empty r (Fin n))) :
    ∃ H : UniformHypergraph r (Fin n), ¬ F.Embeds H ∧ #H.edges = singleTuranNumber F n := by
  rcases exists_isFree_card_edges_eq_turanNumber (isFree_singletonFamily_iff.mpr hF) with
    ⟨H, hH, hcard⟩
  exact ⟨H, isFree_singletonFamily_iff.mp hH, hcard⟩

/-- The single-hypergraph Turán number `singleTuranNumber F n` never exceeds `n.choose r`. -/
theorem singleTuranNumber_le_choose (F : UniformHypergraph r V) (n : ℕ) :
    singleTuranNumber F n ≤ n.choose r := turanNumber_le_choose r (singletonFamily F) n

/-- The **Turán density** `π(F)` of a single `r`-uniform hypergraph `F` on a finite type `V`. -/
noncomputable def singleTuranDensity (F : UniformHypergraph r V) : ℝ :=
  turanDensity r (singletonFamily F)

/-- Definitional unfolding of `singleTuranDensity F`. -/
lemma singleTuranDensity_def (F : UniformHypergraph r V) :
    singleTuranDensity F = turanDensity r (singletonFamily F) := by rfl

/-- The single-hypergraph Turán density `singleTuranDensity F` is nonnegative. -/
theorem singleTuranDensity_nonneg (F : UniformHypergraph r V) : 0 ≤ singleTuranDensity F :=
  turanDensity_nonneg r (singletonFamily F)

/-- The single-hypergraph Turán density `singleTuranDensity F` is at most `1`. -/
theorem singleTuranDensity_le_one (F : UniformHypergraph r V) : singleTuranDensity F ≤ 1 :=
  turanDensity_le_one r (singletonFamily F)

/-- For every `n ≥ r`, `singleTuranDensity F ≤ (singleTuranNumber F n : ℝ) / (n.choose r : ℝ)`. -/
theorem singleTuranDensity_le_singleTuranNumber_div_choose {n : ℕ} (F : UniformHypergraph r V)
    (hrn : r ≤ n) : singleTuranDensity F ≤ (singleTuranNumber F n : ℝ) / (n.choose r : ℝ) :=
  turanDensity_le_turanNumber_div_choose (singletonFamily F) hrn

/-- Convergence of `(singleTuranNumber F n : ℝ) / (n.choose r : ℝ)` to `singleTuranDensity F`. -/
theorem tendsto_singleTuranNumber_div_choose (F : UniformHypergraph r V) :
    Tendsto (fun n : ℕ ↦ (singleTuranNumber F n : ℝ) / (n.choose r : ℝ))
      atTop (nhds (singleTuranDensity F)) :=
  tendsto_turanNumber_div_choose_turanDensity r (singletonFamily F)

/-- Convergence of `r! * singleTuranNumber F n / n ^ r` to `singleTuranDensity F`. -/
theorem tendsto_factorial_mul_singleTuranNumber_div_pow (F : UniformHypergraph r V) :
    Tendsto (fun n : ℕ ↦ (r.factorial : ℝ) * (singleTuranNumber F n : ℝ) / (n : ℝ) ^ r)
      atTop (nhds (singleTuranDensity F)) :=
  tendsto_factorial_mul_turanNumber_div_pow_turanDensity r (singletonFamily F)

/-- If `F₁.Embeds F₂`, then `singleTuranNumber F₁ n ≤ singleTuranNumber F₂ n` for every `n`. -/
theorem singleTuranNumber_mono_of_embeds [Fintype U] [DecidableEq V]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V} (h : F₁.Embeds F₂) (n : ℕ) :
    singleTuranNumber F₁ n ≤ singleTuranNumber F₂ n := by
  rw [singleTuranNumber_def, singleTuranNumber_def, turanNumber_def, turanNumber_def]
  refine Finset.sup_mono fun H hH ↦ ?_
  rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH ⊢
  exact fun h₂ ↦ hH (embeds_trans h h₂)

/-- If `F₁` embeds into `F₂`, then `singleTuranDensity F₁ ≤ singleTuranDensity F₂`. -/
theorem singleTuranDensity_mono_of_embeds [Fintype U] [DecidableEq V]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V} (h : F₁.Embeds F₂) :
    singleTuranDensity F₁ ≤ singleTuranDensity F₂ :=
  le_of_tendsto_of_tendsto (tendsto_singleTuranNumber_div_choose F₁)
    (tendsto_singleTuranNumber_div_choose F₂) <|
    Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast singleTuranNumber_mono_of_embeds h n) (by positivity)

/-- Isomorphic hypergraphs have equal Turán numbers for every `n`. -/
theorem singleTuranNumber_congr [Fintype U] {F₁ : UniformHypergraph r U}
    {F₂ : UniformHypergraph r V} (h : F₁.IsIso F₂) (n : ℕ) :
    singleTuranNumber F₁ n = singleTuranNumber F₂ n := by
  rw [singleTuranNumber_def, singleTuranNumber_def, singletonFamily_congr h]

/-- Isomorphic hypergraphs have equal Turán densities. -/
theorem singleTuranDensity_congr [Fintype U] {F₁ : UniformHypergraph r U}
    {F₂ : UniformHypergraph r V} (h : F₁.IsIso F₂) :
    singleTuranDensity F₁ = singleTuranDensity F₂ := by
  rw [singleTuranDensity_def, singleTuranDensity_def, singletonFamily_congr h]

/-- **Asymptotic embedding upper-bound criterion**: if `1 ≤ #F.edges` and every sufficiently large
`H` on `Fin n` with `1 - r! * #H.edges / n ^ r ≤ q` embeds `F`, then `singleTuranDensity F ≤ 1 - q`.
-/
theorem singleTuranDensity_le_of_eventually_embeds {F : UniformHypergraph r V}
    (hF : 1 ≤ #F.edges) {q : ℝ}
    (h : ∀ᶠ n in atTop, ∀ H : UniformHypergraph r (Fin n),
      1 - (r.factorial : ℝ) * (#H.edges : ℝ) / (n : ℝ) ^ r ≤ q → F.Embeds H) :
    singleTuranDensity F ≤ 1 - q := by
  have hnot_empty : ∀ n : ℕ, ¬ F.Embeds (empty r (Fin n)) := fun n hemb ↦ by
    rcases Finset.card_pos.mp hF with ⟨e, he⟩; rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hedge := (isHom_iff.mp (isEmbed_iff.mp hf).2) e he
    rw [edges_empty] at hedge; exact Finset.notMem_empty _ hedge
  refine le_of_tendsto (tendsto_factorial_mul_singleTuranNumber_div_pow F) ?_
  filter_upwards [h] with n hn
  rcases exists_not_embeds_card_edges_eq_singleTuranNumber (hnot_empty n) with ⟨H, hHfree, hHcard⟩
  have hlt : q < 1 - (r.factorial : ℝ) * (#H.edges : ℝ) / (n : ℝ) ^ r := by
    by_contra hle; exact hHfree (hn H (not_lt.mp hle))
  rw [hHcard] at hlt; linarith

end SingleTuran

/-! ### Active vertices and isolated-vertex deletion -/

section ActiveCore

variable {r : ℕ} {V W : Type*} [DecidableEq V]

/-- The finset of non-isolated (active) vertices of `F`, namely the union of all edges of `F`. -/
def activeVertices (F : UniformHypergraph r V) : Finset V := F.edges.biUnion id

/-- Definitional unfolding of `F.activeVertices`. -/
lemma activeVertices_def (F : UniformHypergraph r V) :
    F.activeVertices = F.edges.biUnion id := by rfl

/-- A vertex `v` belongs to `F.activeVertices` if and only if it lies in some edge of `F`. -/
@[simp, grind =] lemma mem_activeVertices_iff {F : UniformHypergraph r V} {v : V} :
    v ∈ F.activeVertices ↔ ∃ e ∈ F.edges, v ∈ e := by simp [activeVertices_def]

/-- The number of active vertices of an `r`-uniform hypergraph `F` is at most `r * #F.edges`. -/
theorem card_activeVertices_le (F : UniformHypergraph r V) : #F.activeVertices ≤ r * #F.edges := by
  rw [activeVertices_def]
  calc #(F.edges.biUnion id) ≤ ∑ e ∈ F.edges, #e := card_biUnion_le
    _ = ∑ _e ∈ F.edges, r := sum_congr rfl fun e he ↦ F.edge_card e he
    _ = r * #F.edges := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The **active core** of `F`: restriction of `F` to its non-isolated vertices
`↥F.activeVertices`. -/
def activeCore (F : UniformHypergraph r V) : UniformHypergraph r ↥F.activeVertices where
  edges := F.edges.image (Finset.subtype (· ∈ F.activeVertices))
  edge_card _ he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rw [← card_image_of_injective _ Subtype.val_injective,
      show (f.subtype (· ∈ F.activeVertices)).image Subtype.val = f by
        ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨mem_activeVertices_iff.mpr ⟨f, hf, hx⟩, hx⟩⟩]
    exact F.edge_card f hf

/-- Definitional unfolding of `F.activeCore`. -/
lemma activeCore_def (F : UniformHypergraph r V) :
    F.activeCore = ⟨F.edges.image (Finset.subtype (· ∈ F.activeVertices)), fun _ he ↦ by
      rcases mem_image.mp he with ⟨f, hf, rfl⟩
      rw [← card_image_of_injective _ Subtype.val_injective,
        show (f.subtype (· ∈ F.activeVertices)).image Subtype.val = f by
          ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨mem_activeVertices_iff.mpr ⟨f, hf, hx⟩, hx⟩⟩]
      exact F.edge_card f hf⟩ := by rfl

/-- The hyperedge finset of `F.activeCore` is the subtype image of `F.edges`. -/
lemma edges_activeCore (F : UniformHypergraph r V) :
    F.activeCore.edges = F.edges.image (Finset.subtype (· ∈ F.activeVertices)) := by rfl

/-- Deleting isolated vertices preserves the number of hyperedges. -/
@[simp, grind =] lemma card_edges_activeCore (F : UniformHypergraph r V) :
    #F.activeCore.edges = #F.edges := by
  rw [edges_activeCore]
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  rw [← subtype_image_val_eq (fun v hv ↦ mem_activeVertices_iff.mpr ⟨e₁, he₁, hv⟩),
    ← subtype_image_val_eq (fun v hv ↦ mem_activeVertices_iff.mpr ⟨e₂, he₂, hv⟩), hEq]

/-- The active core `F.activeCore` embeds canonically into `F` via `Subtype.val`. -/
theorem activeCore_embeds_self (F : UniformHypergraph r V) : F.activeCore.Embeds F :=
  embeds_iff.mpr ⟨Subtype.val, isEmbed_iff.mpr ⟨Subtype.val_injective, isHom_iff.mpr fun _ he ↦ by
    rw [edges_activeCore] at he; rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rwa [subtype_image_val_eq fun v hv ↦ mem_activeVertices_iff.mpr ⟨f, hf, hv⟩]⟩⟩

/-- When `Fintype.card V ≤ Fintype.card W`, `F.Embeds H ↔ F.activeCore.Embeds H`. -/
theorem embeds_iff_activeCore_embeds_of_card_le [Fintype V] [Fintype W] [DecidableEq W]
    {F : UniformHypergraph r V} {H : UniformHypergraph r W}
    (hcard : Fintype.card V ≤ Fintype.card W) : F.Embeds H ↔ F.activeCore.Embeds H := by
  refine ⟨fun hemb ↦ embeds_trans F.activeCore_embeds_self hemb, fun hemb ↦ ?_⟩
  rcases embeds_iff.mp hemb with ⟨g, hg⟩; rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
  let S : Finset V := F.activeVertices
  let T : Finset W := univ.image g
  have hcomp_le : Fintype.card ↥(Sᶜ : Finset V) ≤ Fintype.card ↥(Tᶜ : Finset W) := by
    have hTcard : #T = #S := by rw [card_image_of_injective _ hginj, card_univ, Fintype.card_coe]
    rw [Fintype.card_coe, Fintype.card_coe, card_compl, card_compl, hTcard]
    exact Nat.sub_le_sub_right hcard #S
  let e₁ := Fintype.equivFin ↥(Sᶜ : Finset V)
  let e₂ := Fintype.equivFin ↥(Tᶜ : Finset W)
  let h : ↥(Sᶜ : Finset V) → ↥(Tᶜ : Finset W) := fun x ↦ e₂.symm (Fin.castLE hcomp_le (e₁ x))
  have hhinj : Function.Injective h :=
    e₂.symm.injective.comp ((Fin.castLE_injective hcomp_le).comp e₁.injective)
  let f : V → W := fun v ↦ if hv : v ∈ S then g ⟨v, hv⟩ else (h ⟨v, mem_compl.mpr hv⟩).val
  have hfinj : Function.Injective f := by
    intro v₁ v₂ hEq; dsimp only [f] at hEq
    by_cases hv₁ : v₁ ∈ S <;> by_cases hv₂ : v₂ ∈ S <;> simp only [hv₁, hv₂, ↓reduceDIte] at hEq
    · exact congrArg Subtype.val (hginj hEq)
    · exact absurd (hEq ▸ mem_image_of_mem g (mem_univ (⟨v₁, hv₁⟩ : ↥F.activeVertices)))
        (mem_compl.mp (h _).property)
    · exact absurd (hEq.symm ▸ mem_image_of_mem g (mem_univ (⟨v₂, hv₂⟩ : ↥F.activeVertices)))
        (mem_compl.mp (h _).property)
    · exact congrArg Subtype.val (hhinj (Subtype.ext hEq))
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have heS : e ⊆ S := fun v hv ↦ mem_activeVertices_iff.mpr ⟨e, he, hv⟩
  have himg : e.image f = (e.subtype (· ∈ F.activeVertices)).image g := by
    ext w; simp only [mem_image, mem_subtype]
    exact ⟨fun ⟨v, hv, hw⟩ ↦ ⟨⟨v, heS hv⟩, hv, by simpa [f, heS hv] using hw⟩,
      fun ⟨⟨v, hvS⟩, hv, hw⟩ ↦ ⟨v, hv, by simpa only [f, show v ∈ S from hvS, ↓reduceDIte]⟩⟩
  rw [himg]; exact (isHom_iff.mp hghom) _ (by rw [edges_activeCore]; exact mem_image_of_mem _ he)

/-- For every `n ≥ Fintype.card V`, deleting isolated vertices leaves the Turán number unchanged. -/
theorem singleTuranNumber_activeCore_eq_of_le [Fintype V] (F : UniformHypergraph r V) {n : ℕ}
    (hn : Fintype.card V ≤ n) : singleTuranNumber F.activeCore n = singleTuranNumber F n := by
  rw [singleTuranNumber_def, singleTuranNumber_def, turanNumber_def, turanNumber_def]
  congr 1; ext H; simp only [mem_freeHypergraphs_iff, isFree_singletonFamily_iff]
  rw [embeds_iff_activeCore_embeds_of_card_le (F := F) (by simpa using hn)]

/-- Deleting isolated vertices preserves the single-hypergraph Turán density. -/
theorem singleTuranDensity_activeCore_eq [Fintype V] (F : UniformHypergraph r V) :
    singleTuranDensity F.activeCore = singleTuranDensity F := by
  have h1' : Tendsto (fun n : ℕ ↦ (singleTuranNumber F n : ℝ) / (n.choose r : ℝ))
      atTop (nhds (singleTuranDensity F.activeCore)) := by
    refine (tendsto_singleTuranNumber_div_choose F.activeCore).congr' ?_
    filter_upwards [eventually_ge_atTop (Fintype.card V)] with n hn
    rw [singleTuranNumber_activeCore_eq_of_le F hn]
  exact tendsto_nhds_unique h1' (tendsto_singleTuranNumber_div_choose F)

end ActiveCore

/-! ### Non-monochromatic `k`-partite hypergraphs and complete-hypergraph lower bounds -/

section NonMonoPartite

/-- The **non-monochromatic `k`-partite `r`-uniform hypergraph** on `Fin n`: `r`-element subsets
containing at least two vertices in distinct residue classes modulo `k`. -/
def nonMonoPartite (r k n : ℕ) : UniformHypergraph r (Fin n) where
  edges := (univ : Finset (Fin n)).powersetCard r |>.filter
    fun e ↦ ∃ x ∈ e, ∃ y ∈ e, x.val % k ≠ y.val % k
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `nonMonoPartite r k n`. -/
lemma nonMonoPartite_def (r k n : ℕ) :
    nonMonoPartite r k n = ⟨(univ : Finset (Fin n)).powersetCard r |>.filter
      fun e ↦ ∃ x ∈ e, ∃ y ∈ e, x.val % k ≠ y.val % k,
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for edges of `nonMonoPartite r k n`. -/
@[simp, grind =] lemma mem_edges_nonMonoPartite_iff {r k n : ℕ} {e : Finset (Fin n)} :
    e ∈ (nonMonoPartite r k n).edges ↔ #e = r ∧ ∃ x ∈ e, ∃ y ∈ e, x.val % k ≠ y.val % k := by
  rw [nonMonoPartite_def]; simp [mem_powersetCard]

/-- If `1 ≤ k`, `1 ≤ r`, and `k * (r - 1) < s`, then `complete r (Fin s)` does not embed into
`nonMonoPartite r k n`. -/
theorem not_embeds_complete_nonMonoPartite {r k s n : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hs : k * (r - 1) < s) : ¬ (complete r (Fin s)).Embeds (nonMonoPartite r k n) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨_, hfhom⟩
  let c : Fin s → Fin k := fun i ↦ ⟨(f i).val % k, Nat.mod_lt _ (by omega)⟩
  have hex : ∃ j : Fin k, r - 1 < #{i ∈ (univ : Finset (Fin s)) | c i = j} := by
    by_contra hall; push Not at hall
    have hle : s ≤ k * (r - 1) := by
      calc s = ∑ j : Fin k, #{i ∈ (univ : Finset (Fin s)) | c i = j} := by
            rw [← card_eq_sum_card_fiberwise (f := c) (t := univ) (fun i _ ↦ mem_univ (c i)),
              card_univ, Fintype.card_fin]
        _ ≤ ∑ _j : Fin k, (r - 1) := sum_le_sum fun j _ ↦ hall j
        _ = k * (r - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rcases hex with ⟨j, hj⟩
  rcases Finset.exists_subset_card_eq (show r ≤ #{i ∈ (univ : Finset (Fin s)) | c i = j} by omega)
    with ⟨e, hesub, hecard⟩
  have hedge := (isHom_iff.mp hfhom) e (mem_edges_complete.mpr hecard)
  rcases (mem_edges_nonMonoPartite_iff.mp hedge).2 with ⟨x, hx, y, hy, hneq⟩
  rcases mem_image.mp hx with ⟨i₁, hi₁, rfl⟩; rcases mem_image.mp hy with ⟨i₂, hi₂, rfl⟩
  exact hneq ((congrArg Fin.val (mem_filter.mp (hesub hi₁)).2).trans
    (congrArg Fin.val (mem_filter.mp (hesub hi₂)).2).symm)

/-- On `k * t` vertices (`1 ≤ k`, `1 ≤ r`), non-monochromatic edges and `k * t.choose r`
monochromatic `r`-subsets partition all `(k * t).choose r` subsets of size `r`. -/
theorem card_edges_nonMonoPartite_mul {r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    #(nonMonoPartite r k (k * t)).edges + k * t.choose r = (k * t).choose r := by
  let S : Finset (Finset (Fin (k * t))) := (univ : Finset (Fin (k * t))).powersetCard r
  let P : Finset (Fin (k * t)) → Prop := fun e ↦ ∃ x ∈ e, ∃ y ∈ e, x.val % k ≠ y.val % k
  let M : Finset (Finset (Fin (k * t))) := S.filter (fun e ↦ ¬ P e)
  have hpart : #(nonMonoPartite r k (k * t)).edges + #M = (k * t).choose r := by
    have hdisj : Disjoint (S.filter P) M := disjoint_filter.mpr fun _ _ hP hnotP ↦ hnotP hP
    have hunion : S.filter P ∪ M = S := by
      ext e; simp only [M, mem_union, mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun he ↦ if hP : P e then Or.inl ⟨he, hP⟩ else Or.inr ⟨he, hP⟩⟩
    simpa [nonMonoPartite_def, S, P, card_powersetCard, card_univ] using
      (card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
  let C : Fin k → Finset (Fin (k * t)) := fun j ↦ univ.filter fun x ↦ x.val % k = j.val
  have hCcard : ∀ j : Fin k, #(C j) = t := fun j ↦ by
    simpa using (card_bij (s := C j) (t := (univ : Finset (Fin t)))
      (fun x _ ↦ ⟨x.val / k, Nat.div_lt_of_lt_mul x.isLt⟩) (fun _ _ ↦ mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
        have hq : x₁.val / k = x₂.val / k := congrArg Fin.val hEq
        exact Fin.ext (by rw [← Nat.div_add_mod x₁.val k, ← Nat.div_add_mod x₂.val k, hq,
          (mem_filter.mp hx₁).2, (mem_filter.mp hx₂).2]))
      (fun q _ ↦ by
        have hlt : q.val * k + j.val < k * t :=
          lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _)
            ((Nat.mul_le_mul_right k q.isLt).trans_eq (mul_comm t k))
        refine ⟨⟨q.val * k + j.val, hlt⟩, mem_filter.mpr ⟨mem_univ _,
          by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]⟩, Fin.ext ?_⟩
        change (q.val * k + j.val) / k = q.val
        rw [mul_comm q.val k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]))
  have hMeq : M = (univ : Finset (Fin k)).biUnion fun j ↦ (C j).powersetCard r := by
    ext e
    simp only [M, S, P, mem_filter, mem_powersetCard, subset_univ, true_and, mem_biUnion, mem_univ]
    refine ⟨fun ⟨her, hmono⟩ ↦ ?_, fun ⟨j, heCj, her⟩ ↦ ⟨her, fun ⟨x, hx, y, hy, hne⟩ ↦
      hne ((mem_filter.mp (heCj hx)).2.trans (mem_filter.mp (heCj hy)).2.symm)⟩⟩
    rcases Finset.card_pos.mp (by omega : 0 < #e) with ⟨x₀, hx₀⟩
    refine ⟨⟨x₀.val % k, Nat.mod_lt _ (by omega)⟩, fun y hy ↦ mem_filter.mpr ⟨mem_univ y, ?_⟩, her⟩
    by_contra hne; exact hmono ⟨x₀, hx₀, y, hy, Ne.symm hne⟩
  have hdisj : Set.PairwiseDisjoint ((univ : Finset (Fin k)) : Set (Fin k))
      fun j ↦ (C j).powersetCard r := by
    intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases mem_powersetCard.mp he₁ with ⟨hsub₁, her⟩; rcases mem_powersetCard.mp he₂ with ⟨hsub₂, _⟩
    rcases Finset.card_pos.mp (by omega : 0 < #e) with ⟨x, hx⟩
    exact hne (Fin.ext ((mem_filter.mp (hsub₁ hx)).2.symm.trans (mem_filter.mp (hsub₂ hx)).2))
  have hMcard : #M = k * t.choose r := by
    rw [hMeq, card_biUnion hdisj]
    calc ∑ j : Fin k, #((C j).powersetCard r)
        = ∑ _j : Fin k, t.choose r := sum_congr rfl fun j _ ↦ by rw [card_powersetCard, hCcard j]
      _ = k * t.choose r := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rwa [← hMcard]

/-- **Non-monochromatic `k`-partite Turán density lower bound**: for `2 ≤ r`, `1 ≤ k`, and
`k * (r - 1) < s`, the Turán density of `complete r (Fin s)` is at least
`1 - 1 / k ^ (r - 1)`. -/
theorem one_sub_inv_pow_le_singleTuranDensity_complete {r k s : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hs : k * (r - 1) < s) :
    1 - 1 / (k : ℝ) ^ (r - 1) ≤ singleTuranDensity (complete r (Fin s)) := by
  have hmul_top : Tendsto (fun t : ℕ ↦ k * t) atTop atTop := tendsto_atTop_atTop.mpr
    fun b ↦ ⟨b, fun t ht ↦ le_trans ht (Nat.le_mul_of_pos_left t (by omega))⟩
  have hright := (tendsto_singleTuranNumber_div_choose (complete r (Fin s))).comp hmul_top
  have hratio : Tendsto (fun t : ℕ ↦ (k : ℝ) * (t.choose r : ℝ) / ((k * t).choose r : ℝ))
      atTop (nhds (1 / (k : ℝ) ^ (r - 1))) := by
    have hscaled := ((tendsto_factorial_mul_choose_div_pow r).div
      ((tendsto_factorial_mul_choose_div_pow r).comp hmul_top) one_ne_zero).const_mul
      (1 / (k : ℝ) ^ (r - 1))
    rw [div_one, mul_one] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [eventually_ge_atTop r] with t ht
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have htpos : 0 < t := by omega
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have hfac0 : (r.factorial : ℝ) ≠ 0 := by positivity
    have hch0 : ((k * t).choose r : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (le_trans ht (Nat.le_mul_of_pos_left t (by omega)))).ne'
    have hpow : (k : ℝ) ^ r = (k : ℝ) * (k : ℝ) ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
    simp only [Pi.div_apply, Function.comp_apply]
    push_cast; rw [mul_pow, hpow]; field_simp [hk0, ht0, hfac0, hch0]
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (1 : ℝ)).sub hratio) hright ?_
  filter_upwards [eventually_ge_atTop r] with t ht
  have hch_pos : (0 : ℝ) < ((k * t).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_trans ht (Nat.le_mul_of_pos_left t (by omega)))
  have hfree : (#(nonMonoPartite r k (k * t)).edges : ℝ) ≤
      (singleTuranNumber (complete r (Fin s)) (k * t) : ℝ) := by
    exact_mod_cast card_edges_le_singleTuranNumber
      (not_embeds_complete_nonMonoPartite hk (by omega) hs)
  have hcount : (#(nonMonoPartite r k (k * t)).edges : ℝ) +
      (k : ℝ) * (t.choose r : ℝ) = ((k * t).choose r : ℝ) := by
    exact_mod_cast card_edges_nonMonoPartite_mul hk (by omega) t
  dsimp only [Function.comp_apply]
  calc 1 - (k : ℝ) * (t.choose r : ℝ) / ((k * t).choose r : ℝ)
      = (((k * t).choose r : ℝ) - (k : ℝ) * (t.choose r : ℝ)) / ((k * t).choose r : ℝ) := by
          rw [sub_div, div_self hch_pos.ne']
    _ ≤ (singleTuranNumber (complete r (Fin s)) (k * t) : ℝ) / ((k * t).choose r : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hch_pos.le

end NonMonoPartite

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma singleTuranNumber_complete_self (r n : ℕ) :
    singleTuranNumber (complete r (Fin r)) n = 0 := by
  rw [singleTuranNumber_def, turanNumber_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
  rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
  suffices hzero : H.edges = ∅ by simp [hzero]
  by_contra hne
  rcases Finset.ne_empty_iff_nonempty.mp hne with ⟨e, he⟩
  let eFin : Fin r ≃ ↥e := (e.equivFinOfCardEq (H.edge_card e he)).symm
  let f : Fin r → Fin n := fun i ↦ (eFin i).val
  refine hH (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨Subtype.val_injective.comp eFin.injective,
    isHom_iff.mpr fun a ha ↦ ?_⟩⟩)
  have himg : a.image f = e := by
    rw [Finset.eq_univ_of_card a (by simpa using mem_edges_complete.mp ha)]
    ext x; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eFin i).property, fun hx ↦ ⟨eFin.symm ⟨x, hx⟩, by simp [f]⟩⟩
  rwa [himg]

/-- Non-vacuity witness: forbidding a single `2`-uniform edge on `Fin 3` forces `0` edges. -/
theorem singleTuranNumber_complete_two_two_three :
    singleTuranNumber (complete 2 (Fin 2)) 3 = 0 := singleTuranNumber_complete_self 2 3

/-- Non-vacuity witness: the Turán density of a single `2`-uniform edge `K_2^{(2)}` is `0`. -/
theorem singleTuranDensity_complete_two_two : singleTuranDensity (complete 2 (Fin 2)) = 0 := by
  refine le_antisymm ?_ (singleTuranDensity_nonneg _)
  have h := singleTuranDensity_le_singleTuranNumber_div_choose (complete 2 (Fin 2)) (n := 2) le_rfl
  rw [singleTuranNumber_complete_self] at h; simpa using h

/-- Separation witness in uniformity `2`: the Turán density of `K_3^{(2)}` is at least `1 / 2`. -/
theorem one_half_le_singleTuranDensity_complete_two_three :
    (1 : ℝ) / 2 ≤ singleTuranDensity (complete 2 (Fin 3)) := by
  have h := one_sub_inv_pow_le_singleTuranDensity_complete (r := 2) (k := 2) (s := 3)
    le_rfl (by omega) (by omega)
  norm_num at h; exact h

/-- Separation witness in uniformity `3`: the Turán density of `K_5^{(3)}` is at least `3 / 4`. -/
theorem three_fourths_le_singleTuranDensity_complete_three_five :
    (3 : ℝ) / 4 ≤ singleTuranDensity (complete 3 (Fin 5)) := by
  have h := one_sub_inv_pow_le_singleTuranDensity_complete (r := 3) (k := 2) (s := 5)
    (by omega) (by omega) (by omega)
  norm_num at h; exact h

end Witnesses

end TauCeti.UniformHypergraph
