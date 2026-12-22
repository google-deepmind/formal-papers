module

public import PaperLib.Combinatorics.Hypergraph.Jump
public import Mathlib.Data.Finset.Sum

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One-Point-Extension Cones and Peng's Uniformity-Lifting Theorem for Non-Jumps

One-point-extension cone constructions and uniformity-lifting of non-jumping hypergraph Turán
densities over `TauCeti.UniformHypergraph`, proved under standard Lean axioms:

1. **One-point-extension cones (`coneExt`)**: for an `r`-uniform hypergraph `G` on `V` and a
   finite auxiliary vertex type `W`, `G.coneExt W` is the `(r + 1)`-uniform hypergraph on `V ⊕ W`
   whose hyperedges adjoin each apex `Sum.inr z` (`z : W`) to each embedded hyperedge `e ∈ G.edges`
   on `V`, satisfying `#(G.coneExt W).edges = #G.edges * Fintype.card W` (`card_edges_coneExt`)
   and the induced-subhypergraph factorization
   `#((G.coneExt W).induce U).edges = #(G.induce U.toLeft).edges * #U.toRight`
   (`card_edges_induce_coneExt`).
2. **Normalized factorial-over-power scaling**: exact multiplicative step
   `((r + 1)! / (r + 1) ^ (r + 1)) = (r! / r ^ r) * (r / (r + 1)) ^ r` for `1 ≤ r`
   (`factorial_div_pow_succ_eq`) and strict decrease on `Set.Ici 1`
   (`factorial_div_pow_strictAntiOn`).
3. **Peng's non-jump uniformity-lifting theorem (2009)**: whenever `2 ≤ r` and `α * r! / r ^ r` is
   a non-jump for uniformity `r`, `α * (r + 1)! / (r + 1) ^ (r + 1)` is a non-jump for uniformity
   `r + 1` (`IsNonJump.mul_factorial_div_pow_succ`), and hence `α * p! / p ^ p` is a non-jump for
   every uniformity `p ≥ r` (`IsNonJump.mul_factorial_div_pow_of_le`).

## Main declarations

- `TauCeti.UniformHypergraph.coneExt`, `coneExt_def`, `mem_edges_coneExt_iff`,
  `card_edges_coneExt`, `coneExt_empty`, `card_edges_induce_coneExt`
- `TauCeti.UniformHypergraph.factorial_div_pow_succ_eq`, `factorial_div_pow_strictAntiOn`
- `TauCeti.UniformHypergraph.IsNonJump.mul_factorial_div_pow_succ`,
  `IsNonJump.mul_factorial_div_pow_of_le`
- `TauCeti.UniformHypergraph.card_edges_coneExt_complete_two_one`,
  `edgeDensity_coneExt_complete_two_one`, `isNonJump_four_fifteen_sixtyfourths_of_three`

## References

* Zilong Yan, Yuejian Peng, *Non-jumping Tur\'an densities of hypergraphs*, arXiv:2112.14943
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter Function

namespace TauCeti.UniformHypergraph

/-! ### 1. One-point-extension cones and induced edge factorization -/

section ConeExt

/-- The `(r + 1)`-uniform **one-point-extension cone** `G.coneExt W` of an `r`-uniform hypergraph
`G` on `V` with finite apex set `W`, defined on `V ⊕ W` with hyperedges
`insert (Sum.inr z) (e.map Function.Embedding.inl)` for `e ∈ G.edges` and `z : W`. -/
def coneExt {r : ℕ} {V : Type*} [DecidableEq V] (G : UniformHypergraph r V)
    (W : Type*) [Fintype W] [DecidableEq W] : UniformHypergraph (r + 1) (V ⊕ W) where
  edges := (G.edges ×ˢ (univ : Finset W)).image fun ez ↦
    insert (Sum.inr ez.2) (ez.1.map (Embedding.inl : V ↪ V ⊕ W))
  edge_card f hf := by
    rcases mem_image.mp hf with ⟨⟨e, z⟩, hez, rfl⟩
    rw [card_insert_of_notMem (by simp), card_map, G.edge_card e (mem_product.mp hez).1]

/-- Definitional unfolding of `G.coneExt W`. -/
lemma coneExt_def {r : ℕ} {V : Type*} [DecidableEq V] (G : UniformHypergraph r V)
    (W : Type*) [Fintype W] [DecidableEq W] :
    G.coneExt W =
      ⟨(G.edges ×ˢ (univ : Finset W)).image fun ez ↦
          insert (Sum.inr ez.2) (ez.1.map (Embedding.inl : V ↪ V ⊕ W)),
        fun f hf ↦ by
          rcases mem_image.mp hf with ⟨⟨e, z⟩, hez, rfl⟩
          rw [card_insert_of_notMem (by simp), card_map,
            G.edge_card e (mem_product.mp hez).1]⟩ := by rfl

/-- Membership characterization for hyperedges of `G.coneExt W`. -/
lemma mem_edges_coneExt_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r V} {W : Type*} [Fintype W] [DecidableEq W]
    {f : Finset (V ⊕ W)} :
    f ∈ (G.coneExt W).edges ↔
      ∃ e ∈ G.edges, ∃ z : W, insert (Sum.inr z) (e.map (Embedding.inl : V ↪ V ⊕ W)) = f := by
  rw [coneExt_def, mem_image]
  simp only [Prod.exists, mem_product, mem_univ, and_true, exists_and_left]

private lemma coneExt_edgeMap_injective {V W : Type*} [DecidableEq V] [DecidableEq W] :
    Injective (fun ez : Finset V × W ↦
      insert (Sum.inr ez.2) (ez.1.map (Embedding.inl : V ↪ V ⊕ W))) := by
  rintro ⟨e₁, z₁⟩ ⟨e₂, z₂⟩ hEq
  have hleft : ∀ e : Finset V, ∀ z : W,
      (insert (Sum.inr z) (e.map (Embedding.inl : V ↪ V ⊕ W))).toLeft = e := fun e z ↦ by
    ext v; simp
  have hright : ∀ e : Finset V, ∀ z : W,
      (insert (Sum.inr z) (e.map (Embedding.inl : V ↪ V ⊕ W))).toRight = ({z} : Finset W) :=
    fun e z ↦ by ext w; simp
  have he : e₁ = e₂ := by
    have h1 := congrArg Finset.toLeft hEq
    rwa [hleft, hleft] at h1
  have hz : z₁ = z₂ := by
    have h2 := congrArg Finset.toRight hEq
    rw [hright, hright] at h2
    exact singleton_injective h2
  exact Prod.ext he hz

/-- Exact hyperedge count of `G.coneExt W`: `#(G.coneExt W).edges = #G.edges * Fintype.card W`. -/
@[simp, grind =] theorem card_edges_coneExt {r : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) (W : Type*) [Fintype W] [DecidableEq W] :
    #(G.coneExt W).edges = #G.edges * Fintype.card W := by
  rw [coneExt_def, card_image_of_injective _ coneExt_edgeMap_injective, card_product, card_univ]

/-- The one-point-extension cone over an edgeless hypergraph is edgeless. -/
@[simp, grind =] theorem coneExt_empty (r : ℕ) (V : Type*) [DecidableEq V]
    (W : Type*) [Fintype W] [DecidableEq W] :
    (empty r V).coneExt W = empty (r + 1) (V ⊕ W) := by
  ext f; simp [mem_edges_coneExt_iff, edges_empty]

/-- **Induced-subhypergraph factorization for `coneExt`**: for every vertex subset
`U : Finset (V ⊕ W)`, the hyperedge count of `(G.coneExt W).induce U` factors as
`#(G.induce U.toLeft).edges * #U.toRight` (with `#U.toLeft + #U.toRight = #U` by
`Finset.card_toLeft_add_card_toRight`). -/
theorem card_edges_induce_coneExt {r : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) (W : Type*) [Fintype W] [DecidableEq W] (U : Finset (V ⊕ W)) :
    #((G.coneExt W).induce U).edges = #(G.induce U.toLeft).edges * #U.toRight := by
  have hEq : ((G.coneExt W).induce U).edges =
      ((G.induce U.toLeft).edges ×ˢ U.toRight).image
        (fun ez ↦ insert (Sum.inr ez.2) (ez.1.map (Embedding.inl : V ↪ V ⊕ W))) := by
    ext f
    simp only [mem_induce_edges_iff, mem_edges_coneExt_iff, mem_image, Prod.exists, mem_product]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e, heG, z, rfl⟩, hsub⟩
      rw [insert_subset_iff, map_inl_subset_iff_subset_toLeft, ← mem_toRight] at hsub
      exact ⟨e, z, ⟨⟨heG, hsub.2⟩, hsub.1⟩, rfl⟩
    · rintro ⟨e, z, ⟨⟨heG, heU⟩, hzU⟩, rfl⟩
      refine ⟨⟨e, heG, z, rfl⟩, ?_⟩
      rw [insert_subset_iff, map_inl_subset_iff_subset_toLeft, ← mem_toRight]
      exact ⟨hzU, heU⟩
  rw [hEq, card_image_of_injective _ coneExt_edgeMap_injective, card_product]

end ConeExt

/-! ### 2. Normalized factorial-over-power step and strict monotonicity -/

section Scaling

/-- Multiplicative recurrence for the normalized factorial-over-power sequence `r! / r ^ r` for
`1 ≤ r`. -/
theorem factorial_div_pow_succ_eq (r : ℕ) (hr : 1 ≤ r) :
    (((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) =
      ((r.factorial : ℝ) / (r : ℝ) ^ r) * ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ r := by
  have hr0 : (r : ℝ) ^ r ≠ 0 := pow_ne_zero r (by positivity)
  have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, div_pow]
  field_simp

private lemma factorial_div_pow_succ_lt {r : ℕ} (hr : 1 ≤ r) :
    ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) <
      (r.factorial : ℝ) / (r : ℝ) ^ r := by
  rw [factorial_div_pow_succ_eq r hr]
  have hlt1 : (r : ℝ) / ((r + 1 : ℕ) : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_self r)
  have hpow : ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ r < 1 :=
    pow_lt_one₀ (by positivity) hlt1 (by omega)
  exact mul_lt_of_lt_one_right (by positivity) hpow

/-- The sequence `r ↦ r! / r ^ r` is strictly decreasing on `{r : ℕ | 1 ≤ r}`. -/
theorem factorial_div_pow_strictAntiOn :
    StrictAntiOn (fun r : ℕ ↦ (r.factorial : ℝ) / (r : ℝ) ^ r) (Set.Ici 1) := by
  intro a ha b _ hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => simpa using factorial_div_pow_succ_lt ha
  | succ d ih =>
      have hstep := factorial_div_pow_succ_lt (r := a + d + 1) (by simp at ha; omega)
      have heq : a + (d + 1) + 1 = a + d + 1 + 1 := by omega
      rw [heq]
      exact hstep.trans (ih (Set.mem_Ici.mpr (by simp at ha; omega)) (by omega))

end Scaling

/-! ### 3. Peng's uniformity-lifting theorem for non-jumps -/

section PengLifting

private lemma card_edges_induceFinset_eq_induce_local {r : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) (U : Finset V) :
    #(G.induceFinset U).edges = #(G.induce U).edges := by
  refine card_bij (fun e _ ↦ e.map (Embedding.subtype _))
    (fun e he ↦ mem_induce_edges_iff.mpr ⟨mem_edges_induceFinset_iff.mp he, fun v hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩; exact u.property⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective (Embedding.subtype _) h) fun f hf ↦ ?_
  rcases mem_induce_edges_iff.mp hf with ⟨hfG, hfU⟩
  have hmap : (f.subtype (· ∈ U)).map (Embedding.subtype _) = f := by
    ext v; simp only [Finset.mem_map, mem_subtype, Embedding.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]; exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hfU hv, hv⟩⟩
  exact ⟨f.subtype (· ∈ U), by rw [mem_edges_induceFinset_iff, hmap]; exact hfG, hmap⟩

private lemma card_edges_induce_le_choose {r : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) (U : Finset V) :
    #(G.induce U).edges ≤ (#U).choose r := by
  rw [← card_powersetCard r U]
  refine card_le_card fun e he ↦ ?_
  rcases mem_induce_edges_iff.mp he with ⟨heG, heU⟩
  exact mem_powersetCard.mpr ⟨heU, G.edge_card e heG⟩

private lemma pow_mul_le_arith_pow {r : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    x ^ r * y ≤ (((r : ℝ) * x + y) / ((r : ℝ) + 1)) ^ (r + 1) := by
  let t : ℝ := (y - x) / (((r : ℝ) + 1) * x)
  have hden : 0 < ((r : ℝ) + 1) * x := by positivity
  have ht : -2 ≤ t := by
    rw [le_div_iff₀ hden]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hx.le]
  have hbern := mul_le_mul_of_nonneg_right (one_add_mul_le_pow ht (r + 1))
    (pow_nonneg hx.le (r + 1))
  have hlhs : (1 + ((r + 1 : ℕ) : ℝ) * t) * x ^ (r + 1) = x ^ r * y := by
    have h1 : (1 + ((r + 1 : ℕ) : ℝ) * t) * x = y := by
      dsimp [t]; push_cast; field_simp; ring
    calc (1 + ((r + 1 : ℕ) : ℝ) * t) * x ^ (r + 1)
        = ((1 + ((r + 1 : ℕ) : ℝ) * t) * x) * x ^ r := by rw [pow_succ]; ring
      _ = x ^ r * y := by rw [h1, mul_comm]
  have hrhs : (1 + t) ^ (r + 1) * x ^ (r + 1) =
      (((r : ℝ) * x + y) / ((r : ℝ) + 1)) ^ (r + 1) := by
    rw [← mul_pow]; congr 1
    dsimp [t]; field_simp; ring
  rwa [hlhs, hrhs] at hbern

private lemma choose_mul_le_pow_div_factorial_mul_pow {r a b : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) :
    (a.choose r : ℝ) * (b : ℝ) ≤
      ((r : ℝ) ^ r / (r.factorial : ℝ)) *
        (((a + b : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) := by
  have hch_nat : r.factorial * a.choose r ≤ a ^ r :=
    Nat.descFactorial_eq_factorial_mul_choose a r ▸ a.descFactorial_le_pow r
  have hch : (a.choose r : ℝ) ≤ ((r : ℝ) ^ r / (r.factorial : ℝ)) * ((a : ℝ) / (r : ℝ)) ^ r := by
    have hr0 : (r : ℝ) ^ r ≠ 0 := pow_ne_zero r (by positivity)
    have hfac : (0 : ℝ) < (r.factorial : ℝ) := by positivity
    rw [div_pow, show ((r : ℝ) ^ r / (r.factorial : ℝ)) * ((a : ℝ) ^ r / (r : ℝ) ^ r) =
      (a : ℝ) ^ r / (r.factorial : ℝ) by field_simp, le_div_iff₀ hfac]
    linarith [show (r.factorial : ℝ) * (a.choose r : ℝ) ≤ (a : ℝ) ^ r from
      by exact_mod_cast hch_nat]
  have hamgm := pow_mul_le_arith_pow (r := r) (x := (a : ℝ) / (r : ℝ)) (y := (b : ℝ))
    (by positivity) (by positivity)
  have hsum : ((r : ℝ) * ((a : ℝ) / (r : ℝ)) + (b : ℝ)) / ((r : ℝ) + 1) =
      ((a + b : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) := by
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  rw [hsum] at hamgm
  calc (a.choose r : ℝ) * (b : ℝ)
      ≤ (((r : ℝ) ^ r / (r.factorial : ℝ)) * ((a : ℝ) / (r : ℝ)) ^ r) * (b : ℝ) :=
          mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg b)
    _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) * (((a : ℝ) / (r : ℝ)) ^ r * (b : ℝ)) := mul_assoc _ _ _
    _ ≤ ((r : ℝ) ^ r / (r.factorial : ℝ)) *
          (((a + b : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) :=
          mul_le_mul_of_nonneg_left hamgm (by positivity)

private lemma tendsto_natDiv_div_self {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ ((n / r : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 / (r : ℝ))) := by
  have hlow : Tendsto (fun n : ℕ ↦ 1 / (r : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 / (r : ℝ))) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hmod : n ≤ r * (n / r) + r := by
      have h1 := Nat.div_add_mod n r
      have h2 := Nat.mod_lt n (by omega : 0 < r)
      omega
    have hreal : (n : ℝ) - (r : ℝ) ≤ (r : ℝ) * ((n / r : ℕ) : ℝ) := by
      have hcast : (n : ℝ) ≤ (r : ℝ) * ((n / r : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hmod
      linarith
    rw [show 1 / (r : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * (n : ℝ)) by
      field_simp, div_le_div_iff₀ (mul_pos hr_pos hn_pos) hn_pos]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hle : (r : ℝ) * ((n / r : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.mul_div_le n r
    rw [div_le_div_iff₀ hn_pos hr_pos]
    linarith

private lemma tendsto_cone_density_factor {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦
      (n.choose r : ℝ) * ((n / r : ℕ) : ℝ) / ((n + n / r).choose (r + 1) : ℝ))
      atTop (nhds (((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ r)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hM_top : Tendsto (fun n : ℕ ↦ n + n / r) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ hn.trans (Nat.le_add_right n _)⟩
  have h1 := tendsto_factorial_mul_choose_div_pow r
  have h2 := ((tendsto_factorial_mul_choose_div_pow (r + 1)).comp hM_top).inv₀ one_ne_zero
  have h3 := tendsto_natDiv_div_self hr
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + n / r : ℕ) : ℝ)) atTop
      (nhds ((r : ℝ) / ((r + 1 : ℕ) : ℝ))) := by
    have hsum : Tendsto (fun n : ℕ ↦ 1 + ((n / r : ℕ) : ℝ) / (n : ℝ)) atTop
        (nhds (((r + 1 : ℕ) : ℝ) / (r : ℝ))) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).add h3 using 1
      push_cast; field_simp
    have hinv : Tendsto (fun n : ℕ ↦ (1 + ((n / r : ℕ) : ℝ) / (n : ℝ))⁻¹) atTop
        (nhds ((r : ℝ) / ((r + 1 : ℕ) : ℝ))) := by
      rw [← inv_div]
      exact hsum.inv₀ (by positivity)
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have hprod := (((h1.mul h2).mul (tendsto_const_nhds (x := ((r + 1 : ℕ) : ℝ)))).mul h3).mul
    (hratio.pow (r + 1))
  have hlim_eq : (((1 * (1 : ℝ)⁻¹) * ((r + 1 : ℕ) : ℝ)) * (1 / (r : ℝ))) *
      ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) = ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ r := by
    rw [pow_succ]; field_simp
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  have hn1 : 1 ≤ n := hr.trans hn
  have hnr : 1 ≤ n / r := Nat.div_pos hn (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hM_ne : ((n + n / r : ℕ) : ℝ) ≠ 0 := by positivity
  have hchM : (((n + n / r).choose (r + 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : r + 1 ≤ n + n / r)).ne'
  have hfac_r : (r.factorial : ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp_def]
  rw [Nat.factorial_succ, Nat.cast_mul, div_pow]
  field_simp
  ring

private lemma exists_subset_induceFinset_edgeDensity_ge {r m : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r V} {S : Finset V} {γ : ℝ}
    (hrm : r ≤ m) (hmS : m ≤ #S) (hdens : γ ≤ ((G.induceFinset S).edgeDensity : ℝ)) :
    ∃ U : Finset V, #U = m ∧ γ ≤ ((G.induceFinset U).edgeDensity : ℝ) := by
  let a : ℕ := #S
  by_contra! hlt
  have hUm : ∀ U ∈ S.powersetCard m, (#(G.induce U).edges : ℝ) < γ * (m.choose r : ℝ) := by
    intro U hU
    have hUcard : #U = m := (mem_powersetCard.mp hU).2
    have hltU := hlt U hUcard
    rw [edgeDensity_def, Fintype.card_coe, hUcard, card_edges_induceFinset_eq_induce_local,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      div_lt_iff₀ (by exact_mod_cast Nat.choose_pos hrm)] at hltU
    exact hltU
  have hne : (S.powersetCard m).Nonempty :=
    card_pos.mp (by rw [card_powersetCard]; exact Nat.choose_pos hmS)
  have hsum_lt := sum_lt_sum_of_nonempty hne hUm
  rw [sum_const, card_powersetCard, nsmul_eq_mul, ← Nat.cast_sum,
    G.sum_card_edges_induce_powersetCard S hrm hmS, Nat.cast_mul] at hsum_lt
  have hS_ge : γ * (a.choose r : ℝ) ≤ (#(G.induce S).edges : ℝ) := by
    rw [edgeDensity_def, Fintype.card_coe, show #S = a from rfl,
      card_edges_induceFinset_eq_induce_local, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      le_div_iff₀ (by exact_mod_cast Nat.choose_pos (hrm.trans hmS))] at hdens
    exact hdens
  have hid : (a.choose m : ℝ) * (γ * (m.choose r : ℝ)) =
      γ * (a.choose r : ℝ) * ((a - r).choose (m - r) : ℝ) := by
    have hc : (a.choose m : ℝ) * (m.choose r : ℝ) =
        (a.choose r : ℝ) * ((a - r).choose (m - r) : ℝ) := by exact_mod_cast Nat.choose_mul hrm
    linear_combination γ * hc
  have hpos : (0 : ℝ) ≤ ((a - r).choose (m - r) : ℝ) := Nat.cast_nonneg _
  have hlow := mul_le_mul_of_nonneg_right hS_ge hpos
  change (#(G.induce S).edges : ℝ) * ((a - r).choose (m - r) : ℝ) <
    (a.choose m : ℝ) * (γ * (m.choose r : ℝ)) at hsum_lt
  linarith

/-- **Peng's single-step uniformity-lifting theorem for non-jumps** (2009): if `2 ≤ r` and
`α * r! / r ^ r` is a non-jump for uniformity `r`, then
`α * (r + 1)! / (r + 1) ^ (r + 1)` is a non-jump for uniformity `r + 1`. -/
theorem IsNonJump.mul_factorial_div_pow_succ {r : ℕ} {α : ℝ} (hr : 2 ≤ r)
    (h : IsNonJump r (α * (r.factorial : ℝ) / (r : ℝ) ^ r)) :
    IsNonJump (r + 1) (α * ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) := by
  let βr : ℝ := α * (r.factorial : ℝ) / (r : ℝ) ^ r
  let βr1 : ℝ := α * ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)
  let κ : ℝ := ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ r
  have hr1 : 1 ≤ r := by omega
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hκ_lt_one : κ < 1 := pow_lt_one₀ (by positivity)
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_self r)) (by omega)
  have hβr1_eq : βr1 = βr * κ := by
    dsimp [βr, βr1, κ]
    rw [mul_div_assoc, mul_div_assoc, factorial_div_pow_succ_eq r hr1, mul_assoc]
  have hβr_pos : 0 < βr :=
    h.nonneg.lt_of_ne' fun h0 ↦ h.not_isJump (h0 ▸ isJump_zero hr)
  have hβr1_pos : 0 < βr1 := by rw [hβr1_eq]; exact mul_pos hβr_pos hκ_pos
  have hβr1_lt_one : βr1 < 1 := by
    calc βr1 = βr * κ := hβr1_eq
      _ < βr * 1 := mul_lt_mul_of_pos_left hκ_lt_one hβr_pos
      _ = βr := mul_one _
      _ < 1 := h.lt_one
  refine isNonJump_iff.mpr ⟨hβr1_pos.le, hβr1_lt_one, fun hJump1 ↦ h.not_isJump ?_⟩
  rcases (isJump_iff_forall_fintype.{0}).mp hJump1 with ⟨_, _, chat, hchat, hJ1⟩
  let c : ℝ := (chat / 2) * (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ^ r
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hκ_inv : (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ^ r * κ = 1 := by
    dsimp [κ]; rw [← mul_pow, div_mul_div_cancel₀ (by positivity), div_self (by positivity),
      one_pow]
  have hgap_eq : βr1 + chat = (βr + 2 * c) * κ := by
    rw [hβr1_eq]; dsimp [c]
    calc βr * κ + chat = βr * κ + chat * ((((r + 1 : ℕ) : ℝ) / (r : ℝ)) ^ r * κ) := by
          rw [hκ_inv, mul_one]
      _ = (βr + 2 * (chat / 2 * (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ^ r)) * κ := by ring
  refine isJump_iff_induceFinset.mpr ⟨h.nonneg, h.lt_one, c, hc_pos, fun ε hε m hrm ↦ ?_⟩
  let θ : ℝ := max (1 / 2) ((βr + c) / (βr + 2 * c))
  have hθ_lt : θ < 1 := max_lt (by norm_num)
    ((div_lt_one (by linarith)).mpr (by linarith))
  let B : ℕ := ⌈2 * ((r + 1).factorial : ℝ) * (m.choose r : ℝ) / (βr1 + chat)⌉₊
  let K : ℕ := B + 1
  rcases (((tendsto_factorial_mul_choose_div_pow (r + 1)).eventually
    (Ioi_mem_nhds hθ_lt)).and
    (eventually_ge_atTop (max (max (m + 1) (r + 1)) K))).exists with ⟨mhat, hmhat_gt, hmhat_ge⟩
  have hmhat_m : m + 1 ≤ mhat := ((le_max_left _ _).trans (le_max_left _ _)).trans hmhat_ge
  have hmhat_r1 : r + 1 ≤ mhat := ((le_max_right _ _).trans (le_max_left _ _)).trans hmhat_ge
  have hmhat_K : K ≤ mhat := (le_max_right _ _).trans hmhat_ge
  have hmhat_pos_nat : 1 ≤ mhat := by omega
  have hg_gt_half : (1 : ℝ) / 2 <
      ((r + 1).factorial : ℝ) * (mhat.choose (r + 1) : ℝ) / (mhat : ℝ) ^ (r + 1) :=
    (le_max_left _ _).trans_lt hmhat_gt
  have hg_ge_ratio : βr + c ≤ (βr + 2 * c) *
      (((r + 1).factorial : ℝ) * (mhat.choose (r + 1) : ℝ) / (mhat : ℝ) ^ (r + 1)) := by
    have hlt := (le_max_right (1 / 2) _).trans_lt hmhat_gt
    exact ((div_lt_iff₀' (by linarith : 0 < βr + 2 * c)).mp hlt).le
  have hmhat_small : (m.choose r : ℝ) * (mhat : ℝ) <
      (βr1 + chat) * (mhat.choose (r + 1) : ℝ) := by
    have hB_lt : (B : ℝ) < (K : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self B)
    have hK_lt : 2 * ((r + 1).factorial : ℝ) * (m.choose r : ℝ) / (βr1 + chat) < (mhat : ℝ) :=
      ((Nat.le_ceil _).trans_lt hB_lt).trans_le (Nat.cast_le.mpr hmhat_K)
    have h1 : 2 * ((r + 1).factorial : ℝ) * (m.choose r : ℝ) < (βr1 + chat) * (mhat : ℝ) :=
      (div_lt_iff₀' (by linarith : 0 < βr1 + chat)).mp hK_lt
    have hmhat_pos : (0 : ℝ) < (mhat : ℝ) := by positivity
    have hpow2 : (mhat : ℝ) ^ 2 ≤ (mhat : ℝ) ^ (r + 1) :=
      pow_le_pow_right₀ (by norm_cast) (by omega)
    have hg' : (mhat : ℝ) ^ (r + 1) <
        2 * ((r + 1).factorial : ℝ) * (mhat.choose (r + 1) : ℝ) := by
      have hpos : (0 : ℝ) < (mhat : ℝ) ^ (r + 1) := by positivity
      linarith [(lt_div_iff₀ hpos).mp hg_gt_half]
    have hfac_pos : (0 : ℝ) < 2 * ((r + 1).factorial : ℝ) := by positivity
    have hmul1 : 2 * ((r + 1).factorial : ℝ) * ((m.choose r : ℝ) * (mhat : ℝ)) <
        (βr1 + chat) * (mhat : ℝ) ^ 2 := by
      linarith [mul_lt_mul_of_pos_right h1 hmhat_pos]
    have hmul2 : (βr1 + chat) * (mhat : ℝ) ^ 2 <
        2 * ((r + 1).factorial : ℝ) * ((βr1 + chat) * (mhat.choose (r + 1) : ℝ)) := by
      calc (βr1 + chat) * (mhat : ℝ) ^ 2
          ≤ (βr1 + chat) * (mhat : ℝ) ^ (r + 1) :=
              mul_le_mul_of_nonneg_left hpow2 (by linarith)
        _ < (βr1 + chat) * (2 * ((r + 1).factorial : ℝ) * (mhat.choose (r + 1) : ℝ)) :=
              mul_lt_mul_of_pos_left hg' (by linarith)
        _ = 2 * ((r + 1).factorial : ℝ) * ((βr1 + chat) * (mhat.choose (r + 1) : ℝ)) := by ring
    exact lt_of_mul_lt_mul_left (hmul1.trans hmul2) hfac_pos.le
  let εhat : ℝ := (ε / 2) * κ
  have hεhat_pos : 0 < εhat := mul_pos (half_pos hε) hκ_pos
  rcases hJ1 εhat hεhat_pos mhat hmhat_r1 with ⟨N0hat, hN0hat⟩
  have hlim_cone : Tendsto (fun n : ℕ ↦ (βr + ε) *
      ((n.choose r : ℝ) * ((n / r : ℕ) : ℝ) / ((n + n / r).choose (r + 1) : ℝ)))
      atTop (nhds ((βr + ε) * κ)) :=
    tendsto_const_nhds.mul (tendsto_cone_density_factor hr1)
  have htarget_lt : βr1 + εhat < (βr + ε) * κ := by
    rw [hβr1_eq]; dsimp [εhat]; nlinarith
  rcases eventually_atTop.mp ((hlim_cone.eventually (Ici_mem_nhds htarget_lt)).and
    (eventually_ge_atTop (max r N0hat))) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn G hG ↦ ?_⟩
  rcases hN₀ n hn with ⟨hcone_ge, hn_max⟩
  have hrn : r ≤ n := (le_max_left r N0hat).trans hn_max
  have hN0hat_n : N0hat ≤ n := (le_max_right r N0hat).trans hn_max
  have hnr_pos : 1 ≤ n / r := Nat.div_pos hrn (by omega)
  let Ghat : UniformHypergraph (r + 1) (Fin n ⊕ Fin (n / r)) := G.coneExt (Fin (n / r))
  have hG_edges : (βr + ε) * (n.choose r : ℝ) ≤ (#G.edges : ℝ) := by
    rw [edgeDensity_def, Fintype.card_fin, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      le_div_iff₀ (by exact_mod_cast Nat.choose_pos hrn)] at hG
    exact hG
  have hGhat_dens : βr1 + εhat ≤ (Ghat.edgeDensity : ℝ) := by
    rw [edgeDensity_def, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      card_edges_coneExt, Fintype.card_fin, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      Nat.cast_mul]
    have hlow : βr1 + εhat ≤ (βr + ε) *
        ((n.choose r : ℝ) * ((n / r : ℕ) : ℝ) / ((n + n / r).choose (r + 1) : ℝ)) := hcone_ge
    refine hlow.trans ?_
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hG_edges (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rcases hN0hat Ghat (by simp; omega) hGhat_dens with ⟨Uhat, hUhat_card, hUhat_dens⟩
  let U₁ : Finset (Fin n) := Uhat.toLeft
  let U₂ : Finset (Fin (n / r)) := Uhat.toRight
  let a : ℕ := #U₁
  let b : ℕ := #U₂
  have hab : a + b = mhat := Uhat.card_toLeft_add_card_toRight.trans hUhat_card
  have hprod_ge : (βr1 + chat) * (mhat.choose (r + 1) : ℝ) ≤
      (#(G.induce U₁).edges : ℝ) * (b : ℝ) := by
    rw [edgeDensity_def, Fintype.card_coe, hUhat_card, card_edges_induceFinset_eq_induce_local,
      card_edges_induce_coneExt, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_mul,
      le_div_iff₀ (by exact_mod_cast Nat.choose_pos hmhat_r1)] at hUhat_dens
    exact hUhat_dens
  have hb_pos : 1 ≤ b := by
    by_contra! hb0
    have hb_eq : b = 0 := by omega
    rw [hb_eq, Nat.cast_zero, mul_zero] at hprod_ge
    have hpos : 0 < (βr1 + chat) * (mhat.choose (r + 1) : ℝ) :=
      mul_pos (by linarith) (by exact_mod_cast Nat.choose_pos hmhat_r1)
    linarith
  have hma : m ≤ a := by
    by_contra! ham
    have h1 : #(G.induce U₁).edges ≤ m.choose r :=
      (G.card_edges_induce_le_choose U₁).trans (Nat.choose_le_choose r ham.le)
    have h2 : b ≤ mhat := by omega
    have hle : (#(G.induce U₁).edges : ℝ) * (b : ℝ) ≤ (m.choose r : ℝ) * (mhat : ℝ) :=
      mul_le_mul (Nat.cast_le.mpr h1) (Nat.cast_le.mpr h2) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hra : r ≤ a := hrm.trans hma
  have ha_pos : 1 ≤ a := by omega
  have hab_bound : (a.choose r : ℝ) * (b : ℝ) ≤
      ((r : ℝ) ^ r / (r.factorial : ℝ)) * ((mhat : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) := by
    have h0 := choose_mul_le_pow_div_factorial_mul_pow (b := b) hr1 ha_pos
    rwa [hab] at h0
  have hU1_edges_ge : (βr + c) * (a.choose r : ℝ) ≤ (#(G.induce U₁).edges : ℝ) := by
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (b : ℝ))
    have hmid_eq : ((βr + 2 * c) *
        (((r + 1).factorial : ℝ) * (mhat.choose (r + 1) : ℝ) / (mhat : ℝ) ^ (r + 1))) *
        (((r : ℝ) ^ r / (r.factorial : ℝ)) * ((mhat : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1)) =
        (βr1 + chat) * (mhat.choose (r + 1) : ℝ) := by
      rw [hgap_eq]; dsimp [κ]
      have hmhat_ne : (mhat : ℝ) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) (by positivity)
      have hfac_ne : (r.factorial : ℝ) ≠ 0 := by positivity
      have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, div_pow, div_pow, pow_succ ((r + 1 : ℕ) : ℝ)]
      field_simp
    calc (βr + c) * (a.choose r : ℝ) * (b : ℝ)
        = (βr + c) * ((a.choose r : ℝ) * (b : ℝ)) := mul_assoc _ _ _
      _ ≤ (βr + c) * (((r : ℝ) ^ r / (r.factorial : ℝ)) *
            ((mhat : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left hab_bound (by linarith)
      _ ≤ ((βr + 2 * c) *
            (((r + 1).factorial : ℝ) * (mhat.choose (r + 1) : ℝ) / (mhat : ℝ) ^ (r + 1))) *
          (((r : ℝ) ^ r / (r.factorial : ℝ)) * ((mhat : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_right hg_ge_ratio (by positivity)
      _ = (βr1 + chat) * (mhat.choose (r + 1) : ℝ) := hmid_eq
      _ ≤ (#(G.induce U₁).edges : ℝ) * (b : ℝ) := hprod_ge
  have hU1_dens : βr + c ≤ ((G.induceFinset U₁).edgeDensity : ℝ) := by
    rw [edgeDensity_def, Fintype.card_coe, show #U₁ = a from rfl,
      card_edges_induceFinset_eq_induce_local, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      le_div_iff₀ (by exact_mod_cast Nat.choose_pos hra)]
    exact hU1_edges_ge
  exact exists_subset_induceFinset_edgeDensity_ge hrm hma hU1_dens

/-- **Peng's uniformity-lifting theorem for non-jumps** (2009): for all integers `2 ≤ r ≤ p` and
every `α : ℝ`, if `α * r! / r ^ r` is a non-jump for uniformity `r`, then `α * p! / p ^ p` is a
non-jump for uniformity `p`. -/
theorem IsNonJump.mul_factorial_div_pow_of_le {r p : ℕ} {α : ℝ}
    (hr : 2 ≤ r) (hrp : r ≤ p)
    (h : IsNonJump r (α * (r.factorial : ℝ) / (r : ℝ) ^ r)) :
    IsNonJump p (α * (p.factorial : ℝ) / (p : ℝ) ^ p) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrp
  induction d with
  | zero => simpa using h
  | succ d ih =>
      simpa [Nat.add_assoc] using
        (ih (Nat.le_add_right r d)).mul_factorial_div_pow_succ (by omega : 2 ≤ r + d)

end PengLifting

/-! ### 4. Concrete cone-extension and non-jump lifting benchmarks -/

section Benchmarks

/-- Concrete benchmark: the one-point-extension cone of `complete 2 (Fin 2)` with apex set `Fin 1`
is a `3`-uniform hypergraph on `3` vertices with `1` hyperedge. -/
theorem card_edges_coneExt_complete_two_one :
    #((complete 2 (Fin 2)).coneExt (Fin 1)).edges = 1 := by
  rw [card_edges_coneExt, card_edges_complete, Fintype.card_fin, Fintype.card_fin]
  decide

/-- Concrete benchmark: the one-point-extension cone of `complete 2 (Fin 2)` with apex set `Fin 1`
has edge density `1`. -/
theorem edgeDensity_coneExt_complete_two_one :
    ((complete 2 (Fin 2)).coneExt (Fin 1)).edgeDensity = 1 := by
  rw [edgeDensity_def, card_edges_coneExt_complete_two_one, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  norm_num

/-- Uniformity `3 → 4` lifting benchmark: Frankl–Rödl's threshold `5 / 9 = (5 / 2) * 3! / 3 ^ 3`
for uniformity `3` lifts under Peng's scaling to `(5 / 2) * 4! / 4 ^ 4 = 15 / 64` for uniformity
`4`. -/
theorem isNonJump_four_fifteen_sixtyfourths_of_three (h : IsNonJump 3 (5 / 9)) :
    IsNonJump 4 (15 / 64) := by
  have h3 : IsNonJump 3 ((5 / 2 : ℝ) * (Nat.factorial 3 : ℝ) / (3 : ℝ) ^ 3) := by
    convert h using 1
    norm_num [Nat.factorial]
  have h4 := h3.mul_factorial_div_pow_succ (by decide : 2 ≤ 3)
  convert h4 using 1
  norm_num [Nat.factorial]

end Benchmarks

end TauCeti.UniformHypergraph
