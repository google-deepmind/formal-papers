module

public import PaperLib.RingTheory.SortableIdeal.Sorting

/-!
# Clique Linear Independence, Uniqueness, and Quadratic Weight Sorting

For `d`-sortable exponent sets `B : Finset (Fin n →₀ ℕ)` and their sorted graphs
`sortedExpGraph B`, this module establishes:

- rational linear independence of prefix-sum and exponent vectors for pairwise sorted sets and
  cliques (`Finsupp.linearIndependent_prefixExpSum_of_pairwise_isSortedExpPair`,
  `Finsupp.linearIndependent_coe_rat_of_isClique`);
- balanced `k`-tuple clique uniqueness (`Finsupp.sum_support_smul_add`,
  `Finsupp.sum_support_smul_single`, `Finsupp.eq_of_isClique_of_degree_eq_of_sum_smul_eq`,
  `Finsupp.eq_of_isClique_of_sum_smul_eq`);
- the positive-integer quadratic sorting weight `Finsupp.sortQuadWeight` and its strict decrease on
  unsorted pairs (`Finsupp.sortQuadWeight_sortExpPair_lt`);
- minimum-weight clique sorting `Finsupp.cliqueSort`, establishing existence, uniqueness, and weak
  and strict weight descent onto clique-supported factorizations
  (`Finsupp.IsSortableExpFinset.existsUnique_isClique_sum_smul_eq`,
  `Finsupp.IsSortableExpFinset.exists_unique_isClique_sum_smul_eq_and_weight_le`), together with
  the concrete `Fin 3` degree-`3` witness `Finsupp.sortQuadWeight_benchExp_lt`.

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finsupp

section CliqueAndWeight
variable {n : ℕ}

/-- Dominance of total prefix-sum score on a sorted exponent pair `(α, β)` forces the `0/1`
interleaving bound `prefixExpSum β r ≤ prefixExpSum α r ≤ prefixExpSum β r + 1` pointwise. -/
lemma prefixExpSum_le_of_isSortedExpPair_of_sum_le {α β : Fin n →₀ ℕ}
    (hsort : IsSortedExpPair α β)
    (hsum : (∑ r : Fin n, prefixExpSum β r) ≤ ∑ r : Fin n, prefixExpSum α r) (r : Fin n) :
    prefixExpSum β r ≤ prefixExpSum α r ∧ prefixExpSum α r ≤ prefixExpSum β r + 1 := by
  rcases isSortedExpPair_iff_prefixExpSum.mp hsort with h | h
  · exact h r
  · have hsum_eq : (∑ s : Fin n, prefixExpSum α s) = ∑ s : Fin n, prefixExpSum β s :=
      le_antisymm (Finset.sum_le_sum fun s _ ↦ (h s).1) hsum
    have heq := (Finset.sum_eq_sum_iff_of_le (fun s _ ↦ (h s).1)).mp hsum_eq r (Finset.mem_univ r)
    omega

/-- **Clique linear independence of prefix-sum vectors over `ℚ`.** If `0 < n`, `1 ≤ d`, every
`α ∈ C` has degree `d`, and elements of `C` are pairwise sorted, then the `ℚ`-vectors
`fun r ↦ (prefixExpSum x.1 r : ℚ)` (`x : ↥C`) are `ℚ`-linearly independent. -/
theorem linearIndependent_prefixExpSum_of_pairwise_isSortedExpPair {d : ℕ} (hn : 0 < n)
    (hd : 1 ≤ d) {C : Finset (Fin n →₀ ℕ)} (hdeg : ∀ α ∈ C, α.degree = d)
    (hsort : (C : Set (Fin n →₀ ℕ)).Pairwise IsSortedExpPair) :
    LinearIndependent ℚ (fun x : ↥C ↦ (fun r : Fin n ↦ (prefixExpSum x.val r : ℚ))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc x₀
  have hpair : ∀ x y : ↥C, IsSortedExpPair x.val y.val := fun x y ↦
    if hxy : x.val =
        y.val then hxy ▸ isSortedExpPair_self x.val else hsort x.property y.property hxy
  have hval : ∀ r : Fin n, ∑ x : ↥C, c x * (prefixExpSum x.val r : ℚ) = 0 := fun r ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc r
  have hsum_c : ∑ x : ↥C, c x = 0 := by
    have hlast := hval ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hcongr : (∑ x : ↥C, c x * (prefixExpSum x.val ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℚ)) =
        (∑ x : ↥C, c x) * (d : ℚ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [prefixExpSum_last x.val hn, hdeg x.val x.property]
    rw [hcongr, mul_eq_zero] at hlast
    exact hlast.resolve_right (Nat.cast_ne_zero.mpr (by omega))
  by_contra hx₀
  let S : Finset ↥C := Finset.univ.filter fun x : ↥C ↦ c x ≠ 0
  have hS_sum : ∑ x ∈ S, c x = 0 := by
    rw [← hsum_c]
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by simpa [S] using hx
  have hS_val : ∀ r : Fin n, ∑ x ∈ S, c x * (prefixExpSum x.val r : ℚ) = 0 := fun r ↦ by
    rw [← hval r]
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
      have hx0 : c x = 0 := by simpa [S] using hx
      simp [hx0]
  let key : ↥C → ℕ := fun x ↦ ∑ r : Fin n, prefixExpSum x.val r
  obtain ⟨u₁, hu₁S, hu₁_max⟩ := S.exists_max_image key ⟨x₀, by simp [S, hx₀]⟩
  have hu₁_ne : c u₁ ≠ 0 := by simpa [S] using hu₁S
  let S' : Finset ↥C := S.erase u₁
  by_cases hS'_emp : S' = ∅
  · have hSu₁ : S = {u₁} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ by by_contra hxu₁; exact Finset.notMem_empty x (hS'_emp ▸
        Finset.mem_erase.mpr ⟨hxu₁, hx⟩), fun hx ↦ hx ▸ hu₁S⟩
    rw [hSu₁, Finset.sum_singleton] at hS_sum; exact hu₁_ne hS_sum
  · obtain ⟨u₂, hu₂S', hu₂_max⟩ := S'.exists_max_image key
      (Finset.ne_empty_iff_nonempty.mp hS'_emp)
    have hu₂_ne_u₁ : u₂.val ≠ u₁.val := fun heq ↦ (Finset.mem_erase.mp hu₂S').1 (Subtype.ext heq)
    have hdom₁₂ := prefixExpSum_le_of_isSortedExpPair_of_sum_le (hpair u₁ u₂)
      (hu₁_max u₂ (Finset.mem_of_mem_erase hu₂S'))
    have hex_r : ∃ r : Fin n, prefixExpSum u₂.val r ≠ prefixExpSum u₁.val r := by
      by_contra! hall; exact hu₂_ne_u₁ (prefixExpSum_eq_iff.mp hall)
    obtain ⟨r₀, hr₀_ne⟩ := hex_r
    have hr₀_eq : prefixExpSum u₁.val r₀ = prefixExpSum u₂.val r₀ + 1 := by have := hdom₁₂ r₀; omega
    have hS'_const : ∀ v ∈ S', prefixExpSum v.val r₀ = prefixExpSum u₂.val r₀ := fun v hv ↦ by
      have h1 := (prefixExpSum_le_of_isSortedExpPair_of_sum_le (hpair u₁ v)
        (hu₁_max v (Finset.mem_of_mem_erase hv)) r₀).2
      have h2 := (prefixExpSum_le_of_isSortedExpPair_of_sum_le (hpair u₂ v) (hu₂_max v hv) r₀).1
      omega
    have heval := hS_val r₀
    rw [← Finset.add_sum_erase S _ hu₁S] at heval hS_sum
    have hsum_S' : ∑ x ∈ S', c x * (prefixExpSum x.val r₀ : ℚ) =
        (∑ x ∈ S', c x) * (prefixExpSum u₂.val r₀ : ℚ) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v hv ↦ by rw [hS'_const v hv]
    change c u₁ * (prefixExpSum u₁.val r₀ : ℚ) + ∑ x ∈ S', c x * (prefixExpSum x.val r₀ : ℚ) = 0
      at heval
    change c u₁ + ∑ x ∈ S', c x = 0 at hS_sum
    rw [hr₀_eq, hsum_S'] at heval
    push_cast at heval; exact hu₁_ne (by nlinarith)

private def prefixRatLinearMap : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun f r := ∑ i ∈ Finset.Iic r, f i
  map_add' _ _ := funext fun _ ↦ Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum]

/-- **Clique linear independence of exponent vectors over `ℚ`.** Under the hypotheses of
`linearIndependent_prefixExpSum_of_pairwise_isSortedExpPair`, the exponent vectors
`fun i ↦ (x.1 i : ℚ)` (`x : ↥C`) are `ℚ`-linearly independent. -/
theorem linearIndependent_coe_rat_of_pairwise_isSortedExpPair {d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    {C : Finset (Fin n →₀ ℕ)} (hdeg : ∀ α ∈ C, α.degree = d)
    (hsort : (C : Set (Fin n →₀ ℕ)).Pairwise IsSortedExpPair) :
    LinearIndependent ℚ (fun x : ↥C ↦ (fun i : Fin n ↦ (x.val i : ℚ))) := by
  refine LinearIndependent.of_comp prefixRatLinearMap ?_
  have hcomp : (prefixRatLinearMap ∘ fun x : ↥C ↦ (fun i : Fin n ↦ (x.val i : ℚ))) =
      fun x : ↥C ↦ (fun r : Fin n ↦ (prefixExpSum x.val r : ℚ)) := by
    funext x r; simp [prefixRatLinearMap, prefixExpSum_def]
  rw [hcomp]; exact linearIndependent_prefixExpSum_of_pairwise_isSortedExpPair hn hd hdeg hsort

/-- Clique linear independence of prefix-sum vectors over `ℚ` for a clique `C` in
`sortedExpGraph B`. -/
theorem linearIndependent_prefixExpSum_of_isClique {d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    {B : Finset (Fin n →₀ ℕ)} (hdeg : ∀ α ∈ B, α.degree = d)
    {C : Finset ↥B} (hclique : (sortedExpGraph B).IsClique (C : Set ↥B)) :
    LinearIndependent ℚ (fun x : ↥C ↦ (fun r : Fin n ↦ (prefixExpSum x.val.val r : ℚ))) := by
  let emb : ↥B ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hdeg' : ∀ α ∈ C.map emb, α.degree = d := fun α hα ↦ by
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hα; exact hdeg b.val b.property
  have hsort' : ((C.map emb : Finset (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)).Pairwise IsSortedExpPair :=
    fun α hα β hβ hne ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hα
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hβ
    exact (hclique hu hv (fun huv ↦ hne (congrArg Subtype.val huv))).2
  have hli := linearIndependent_prefixExpSum_of_pairwise_isSortedExpPair hn hd hdeg' hsort'
  let f : ↥C → ↥(C.map emb) := fun x ↦ ⟨x.val.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (Subtype.ext (by simpa [f] using congrArg Subtype.val hxy))
  exact hli.comp f hf_inj

/-- Clique linear independence of exponent vectors over `ℚ` for a clique `C` in
`sortedExpGraph B`. -/
theorem linearIndependent_coe_rat_of_isClique {d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    {B : Finset (Fin n →₀ ℕ)} (hdeg : ∀ α ∈ B, α.degree = d)
    {C : Finset ↥B} (hclique : (sortedExpGraph B).IsClique (C : Set ↥B)) :
    LinearIndependent ℚ (fun x : ↥C ↦ (fun i : Fin n ↦ (x.val.val i : ℚ))) := by
  refine LinearIndependent.of_comp prefixRatLinearMap ?_
  have hcomp : (prefixRatLinearMap ∘ fun x : ↥C ↦ (fun i : Fin n ↦ (x.val.val i : ℚ))) =
      fun x : ↥C ↦ (fun r : Fin n ↦ (prefixExpSum x.val.val r : ℚ)) := by
    funext x r; simp [prefixRatLinearMap, prefixExpSum_def]
  rw [hcomp]; exact linearIndependent_prefixExpSum_of_isClique hn hd hdeg hclique

/-- Additivity of the weighted exponent sum `∑ b ∈ a.support, a b • b.1` on `↥B →₀ ℕ`. -/
lemma sum_support_smul_add {B : Finset (Fin n →₀ ℕ)} (x y : ↥B →₀ ℕ) :
    (∑ b ∈ (x + y).support, (x + y) b • b.val) =
      (∑ b ∈ x.support, x b • b.val) + ∑ b ∈ y.support, y b • b.val :=
  Finsupp.sum_add_index' (f := x) (g := y) (h := fun b m ↦ m • b.val)
    (fun _ ↦ zero_smul ℕ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Weighted exponent sum evaluation on a single generator `Finsupp.single u 1`. -/
lemma sum_support_smul_single {B : Finset (Fin n →₀ ℕ)} (u : ↥B) :
    (∑ b ∈ (Finsupp.single u (1 : ℕ)).support, (Finsupp.single u (1 : ℕ)) b • b.val) = u.val :=
  (Finsupp.sum_single_index (a := u) (b := (1 : ℕ))
    (h := fun b m ↦ m • b.val) (zero_smul ℕ _)).trans (one_smul ℕ u.val)

private lemma max_clique_prefixExpSum_eq {B : Finset (Fin n →₀ ℕ)} {a : ↥B →₀ ℕ} {k : ℕ}
    (hk : a.degree = k) (hk1 : 1 ≤ k) (hc : (sortedExpGraph B).IsClique (a.support : Set ↥B)) :
    ∃ u ∈ a.support, ∀ r : Fin n,
      prefixExpSum u.val r = (prefixExpSum (∑ b ∈ a.support, a b • b.val) r + (k - 1)) / k := by
  have hne : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun ha0 ↦ by
    rw [ha0, map_zero] at hk; omega
  obtain ⟨u, hu_mem, hu_max⟩ := a.support.exists_max_image
    (fun b : ↥B ↦ ∑ r : Fin n, prefixExpSum b.val r) hne
  refine ⟨u, hu_mem, fun r ↦ ?_⟩
  have hpair : ∀ v ∈ a.support,
      prefixExpSum v.val r ≤ prefixExpSum u.val r ∧
          prefixExpSum u.val r ≤ prefixExpSum v.val r + 1 :=
    fun v hv ↦ prefixExpSum_le_of_isSortedExpPair_of_sum_le
      (if huv : u = v then huv ▸ isSortedExpPair_self u.val else (hc hu_mem hv huv).2)
      (hu_max v hv) r
  set M := prefixExpSum u.val r
  set PΓ := prefixExpSum (∑ b ∈ a.support, a b • b.val) r
  have hPΓ : PΓ = ∑ b ∈ a.support, a b * prefixExpSum b.val r := by simp [PΓ, prefixExpSum_sum]
  have hk_sum : ∑ b ∈ a.support, a b = k := hk ▸ Finsupp.degree_apply a
  have hupper : PΓ ≤ k * M := by
    rw [hPΓ, ← hk_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun v hv ↦ Nat.mul_le_mul_left (a v) (hpair v hv).1
  have hu_pos : 1 ≤ a u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu_mem)
  have hlower : k * M ≤ PΓ + (k - 1) := by
    have hrest : ∑ v ∈ a.support.erase u, a v * M ≤
        (∑ v ∈ a.support.erase u, a v * prefixExpSum v.val r) + ∑ v ∈ a.support.erase u, a v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hv_le := (hpair v (Finset.mem_of_mem_erase hv)).2
      calc a v * M ≤ a v * (prefixExpSum v.val r + 1) := Nat.mul_le_mul_left _ hv_le
        _ = a v * prefixExpSum v.val r + a v := by ring
    have hsplit_M : k * M = a u * M + ∑ v ∈ a.support.erase u, a v * M := by
      rw [← hk_sum, Finset.sum_mul, ← Finset.add_sum_erase _ _ hu_mem]
    have hsplit_P : PΓ = a u * M + ∑ v ∈ a.support.erase u, a v * prefixExpSum v.val r := by
      rw [hPΓ, ← Finset.add_sum_erase _ _ hu_mem]
    have hsplit_k : k = a u + ∑ v ∈ a.support.erase u, a v := by
      rw [← hk_sum, ← Finset.add_sum_erase _ _ hu_mem]
    omega
  symm
  refine Nat.div_eq_of_lt_le (by rw [mul_comm]; exact hlower) ?_
  calc PΓ + (k - 1) ≤ k * M + (k - 1) := Nat.add_le_add_right hupper _
    _ < k * M + k := by omega
    _ = (M + 1) * k := by ring

/-- **Balanced `k`-tuple clique uniqueness.** If `a₁, a₂ : ↥B →₀ ℕ` have equal total degree,
their supports are cliques in `sortedExpGraph B`, and they have the same weighted exponent sum
`∑ b, a₁ b • b.1 = ∑ b, a₂ b • b.1`, then `a₁ = a₂`. -/
theorem eq_of_isClique_of_degree_eq_of_sum_smul_eq {B : Finset (Fin n →₀ ℕ)}
    {a₁ a₂ : ↥B →₀ ℕ} (hdeg : a₁.degree = a₂.degree)
    (hc₁ : (sortedExpGraph B).IsClique (a₁.support : Set ↥B))
    (hc₂ : (sortedExpGraph B).IsClique (a₂.support : Set ↥B))
    (hsum : ∑ b ∈ a₁.support, a₁ b • b.val = ∑ b ∈ a₂.support, a₂ b • b.val) : a₁ = a₂ := by
  suffices ∀ (k : ℕ) (x₁ x₂ : ↥B →₀ ℕ), x₁.degree = k → x₂.degree = k →
      (sortedExpGraph B).IsClique (x₁.support : Set ↥B) →
      (sortedExpGraph B).IsClique (x₂.support : Set ↥B) →
      (∑ b ∈ x₁.support, x₁ b • b.val) = (∑ b ∈ x₂.support, x₂ b • b.val) → x₁ = x₂ from
    this a₁.degree a₁ a₂ rfl hdeg.symm hc₁ hc₂ hsum
  intro k
  induction k with
  | zero =>
    intro x₁ x₂ hx₁ hx₂ _ _ _
    rw [(Finsupp.degree_eq_zero_iff x₁).mp hx₁, (Finsupp.degree_eq_zero_iff x₂).mp hx₂]
  | succ k' ih =>
    intro x₁ x₂ hx₁ hx₂ hx₁_c hx₂_c hx_sum
    obtain ⟨u₁, hu₁_mem, hu₁_eq⟩ := max_clique_prefixExpSum_eq hx₁ (by omega) hx₁_c
    obtain ⟨u₂, hu₂_mem, hu₂_eq⟩ := max_clique_prefixExpSum_eq hx₂ (by omega) hx₂_c
    have hu_eq : u₁ = u₂ := Subtype.ext <| prefixExpSum_eq_iff.mp fun r ↦ by
      rw [hu₁_eq r, hu₂_eq r, hx_sum]
    subst hu_eq
    obtain ⟨x₁', rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu₁_mem)))
    obtain ⟨x₂', rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu₂_mem)))
    have hsub : ∀ c : ↥B →₀ ℕ,
        (c.support : Set ↥B) ⊆ ((Finsupp.single u₁ 1 + c).support : Set ↥B) := fun c x hx ↦ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx ⊢
      have := add_apply (Finsupp.single u₁ 1) c x; omega
    have hdeg₁' : x₁'.degree = k' := by rw [map_add, Finsupp.degree_single] at hx₁; omega
    have hdeg₂' : x₂'.degree = k' := by rw [map_add, Finsupp.degree_single] at hx₂; omega
    rw [sum_support_smul_add, sum_support_smul_add, sum_support_smul_single] at hx_sum
    rw [ih x₁' x₂' hdeg₁' hdeg₂' (hx₁_c.subset (hsub x₁')) (hx₂_c.subset (hsub x₂'))
      (add_left_cancel hx_sum)]

/-- **Clique uniqueness in positive uniform degree.** When `1 ≤ d` and every `α ∈ B` has degree `d`,
any two clique-supported `a₁, a₂ : ↥B →₀ ℕ` with the same exponent sum are equal. -/
theorem eq_of_isClique_of_sum_smul_eq {d : ℕ} (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : ∀ α ∈ B, α.degree = d) {a₁ a₂ : ↥B →₀ ℕ}
    (hc₁ : (sortedExpGraph B).IsClique (a₁.support : Set ↥B))
    (hc₂ : (sortedExpGraph B).IsClique (a₂.support : Set ↥B))
    (hsum : ∑ b ∈ a₁.support, a₁ b • b.val = ∑ b ∈ a₂.support, a₂ b • b.val) : a₁ = a₂ := by
  have hdeg_sum : ∀ a : ↥B →₀ ℕ, (∑ b ∈ a.support, a b • b.val).degree = a.degree * d := fun a ↦ by
    rw [map_sum, Finsupp.degree_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [map_nsmul, smul_eq_mul, hB b.val b.property]
  have hmul : a₁.degree * d = a₂.degree * d := by rw [← hdeg_sum a₁, ← hdeg_sum a₂, hsum]
  exact eq_of_isClique_of_degree_eq_of_sum_smul_eq (Nat.eq_of_mul_eq_mul_right hd hmul) hc₁ hc₂ hsum

/-- Quadratic sorting weight on `Fin n →₀ ℕ` at degree bound `d`. -/
def sortQuadWeight (n d : ℕ) (α : Fin n →₀ ℕ) : ℕ :=
  (n ^ 2 * d ^ 2 + 1) * (∑ r : Fin n, prefixExpSum α r ^ 2) +
    n ^ 2 * d ^ 2 - (∑ r : Fin n, prefixExpSum α r) ^ 2

/-- Definitional unfolding of `Finsupp.sortQuadWeight`. -/
lemma sortQuadWeight_def (n d : ℕ) (α : Fin n →₀ ℕ) :
    sortQuadWeight n d α =
      (n ^ 2 * d ^ 2 + 1) * (∑ r : Fin n, prefixExpSum α r ^ 2) +
        n ^ 2 * d ^ 2 - (∑ r : Fin n, prefixExpSum α r) ^ 2 := rfl

/-- Guard bound for `sortQuadWeight`: when `α.degree ≤ d`, `(∑ r, prefixExpSum α r) ^ 2 ≤ n^2 d^2`.
-/
theorem sq_sum_prefixExpSum_le {d : ℕ} {α : Fin n →₀ ℕ} (hα : α.degree ≤ d) :
    (∑ r : Fin n, prefixExpSum α r) ^ 2 ≤ n ^ 2 * d ^ 2 := by
  have hsum : ∑ r : Fin n, prefixExpSum α r ≤ n * d :=
    (Finset.sum_le_sum fun r _ ↦ (prefixExpSum_le_degree α r).trans hα).trans (by simp)
  exact (Nat.pow_le_pow_left hsum 2).trans_eq (by ring)

private lemma coe_int_sortQuadWeight {d : ℕ} {α : Fin n →₀ ℕ} (hα : α.degree ≤ d) :
    (sortQuadWeight n d α : ℤ) =
      ((n : ℤ) ^ 2 * (d : ℤ) ^ 2 + 1) * (∑ r : Fin n, (prefixExpSum α r : ℤ) ^ 2) +
        (n : ℤ) ^ 2 * (d : ℤ) ^ 2 - (∑ r : Fin n, (prefixExpSum α r : ℤ)) ^ 2 := by
  have hle : (∑ r : Fin n, prefixExpSum α r) ^ 2 ≤
      (n ^ 2 * d ^ 2 + 1) * (∑ r : Fin n, prefixExpSum α r ^ 2) + n ^ 2 * d ^ 2 :=
    (sq_sum_prefixExpSum_le hα).trans (Nat.le_add_left _ _)
  rw [sortQuadWeight_def, Nat.cast_sub hle]; push_cast; rfl

private lemma halving_sq_le (a b : ℕ) :
    (((a + b + 1) / 2 : ℕ) : ℤ) ^ 2 + (((a + b) / 2 : ℕ) : ℤ) ^ 2 ≤ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 :=
  by
  set p := (a + b + 1) / 2
  set q := (a + b) / 2
  have hpq_nat : p + q = a + b := by omega
  have hpq_sum : (p : ℤ) + (q : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hpq_nat
  have hpq_cases : p = q ∨ (p = q + 1 ∧ a ≠ b) := by omega
  rcases hpq_cases with hpq | ⟨hp, hne⟩
  · have hpqz : (p : ℤ) = (q : ℤ) := by exact_mod_cast hpq
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  · have hpz : (p : ℤ) = (q : ℤ) + 1 := by exact_mod_cast hp
    have hdiff1 : 1 ≤ ((a : ℤ) - b) ^ 2 := by
      have : (a : ℤ) - b ≤ -1 ∨ 1 ≤ (a : ℤ) - b := by omega
      rcases this with h | h <;> nlinarith
    nlinarith

private lemma halving_sq_add_two_le_of_dist_ge_two {a b : ℕ} (h : a + 2 ≤ b ∨ b + 2 ≤ a) :
    (((a + b + 1) / 2 : ℕ) : ℤ) ^ 2 + (((a + b) / 2 : ℕ) : ℤ) ^ 2 + 2 ≤
      (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
  set p := (a + b + 1) / 2
  set q := (a + b) / 2
  have hpq_nat : p + q = a + b := by omega
  have hpq_sum : (p : ℤ) + (q : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hpq_nat
  have hpq_cases : p = q ∨ (p = q + 1 ∧ (a + 3 ≤ b ∨ b + 3 ≤ a)) := by omega
  rcases hpq_cases with hpq | ⟨hp, h3⟩
  · have hpqz : (p : ℤ) = (q : ℤ) := by exact_mod_cast hpq
    have hdiff4 : 4 ≤ ((a : ℤ) - b) ^ 2 := by
      have : (a : ℤ) - b ≤ -2 ∨ 2 ≤ (a : ℤ) - b := by omega
      rcases this with h2 | h2 <;> nlinarith
    nlinarith
  · have hpz : (p : ℤ) = (q : ℤ) + 1 := by exact_mod_cast hp
    have hdiff9 : 9 ≤ ((a : ℤ) - b) ^ 2 := by
      have : (a : ℤ) - b ≤ -3 ∨ 3 ≤ (a : ℤ) - b := by omega
      rcases this with h3' | h3' <;> nlinarith
    nlinarith

/-- **Strict quadratic-weight decrease on unsorted pairs.** For `α, β : Fin n →₀ ℕ` of degree `d`
with `¬ IsSortedExpPair α β`, Sturmfels's sorting operator strictly decreases total
`sortQuadWeight`. -/
theorem sortQuadWeight_sortExpPair_lt {d : ℕ} {α β : Fin n →₀ ℕ}
    (hα : α.degree = d) (hβ : β.degree = d) (hunsort : ¬ IsSortedExpPair α β) :
    sortQuadWeight n d (sortExpPair α β).1 + sortQuadWeight n d (sortExpPair α β).2 <
      sortQuadWeight n d α + sortQuadWeight n d β := by
  set α' := (sortExpPair α β).1
  set β' := (sortExpPair α β).2
  have hα' : α'.degree = d := degree_sortExpPair_fst_of_degree_eq hα hβ
  have hβ' : β'.degree = d := degree_sortExpPair_snd_of_degree_eq hα hβ
  suffices hlt : (sortQuadWeight n d α' : ℤ) + (sortQuadWeight n d β' : ℤ) <
      (sortQuadWeight n d α : ℤ) + (sortQuadWeight n d β : ℤ) by exact_mod_cast hlt
  rw [coe_int_sortQuadWeight hα'.le, coe_int_sortQuadWeight hβ'.le,
    coe_int_sortQuadWeight hα.le, coe_int_sortQuadWeight hβ.le]
  set N : ℤ := (n : ℤ) ^ 2 * (d : ℤ) ^ 2
  set A : ℤ := ∑ r : Fin n, (prefixExpSum α r : ℤ)
  set B₀ : ℤ := ∑ r : Fin n, (prefixExpSum β r : ℤ)
  set A' : ℤ := ∑ r : Fin n, (prefixExpSum α' r : ℤ)
  set B' : ℤ := ∑ r : Fin n, (prefixExpSum β' r : ℤ)
  have hAB_sum : A' + B' = A + B₀ := by
    simp only [A', B', A, B₀, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : prefixExpSum α' r + prefixExpSum β' r = prefixExpSum α r + prefixExpSum β r := by
      simp only [α', β', prefixExpSum_sortExpPair_fst, prefixExpSum_sortExpPair_snd]; omega
    exact_mod_cast hr
  have hA_bounds : 0 ≤ A ∧ A ≤ (n : ℤ) * d := by
    refine ⟨Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _, ?_⟩
    have hsum : ∑ r : Fin n, prefixExpSum α r ≤ n * d :=
      (Finset.sum_le_sum fun r _ ↦ hα ▸ prefixExpSum_le_degree α r).trans (by simp)
    simpa [A] using (Nat.cast_le (α := ℤ).mpr hsum)
  have hB_bounds : 0 ≤ B₀ ∧ B₀ ≤ (n : ℤ) * d := by
    refine ⟨Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _, ?_⟩
    have hsum : ∑ r : Fin n, prefixExpSum β r ≤ n * d :=
      (Finset.sum_le_sum fun r _ ↦ hβ ▸ prefixExpSum_le_degree β r).trans (by simp)
    simpa [B₀] using (Nat.cast_le (α := ℤ).mpr hsum)
  have hN_nonneg : 0 ≤ N := by positivity
  by_cases hgap : ∃ r : Fin n, prefixExpSum α r + 2 ≤ prefixExpSum β r ∨
      prefixExpSum β r + 2 ≤ prefixExpSum α r
  · obtain ⟨r₀, hr₀⟩ := hgap
    have hsq_diff : 2 ≤ ((∑ r : Fin n, (prefixExpSum α r : ℤ) ^ 2) +
        ∑ r : Fin n, (prefixExpSum β r : ℤ) ^ 2) -
        ((∑ r : Fin n, (prefixExpSum α' r : ℤ) ^ 2) +
          ∑ r : Fin n, (prefixExpSum β' r : ℤ) ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have hterm_nonneg : ∀ r : Fin n,
          0 ≤ (prefixExpSum α r : ℤ) ^ 2 + (prefixExpSum β r : ℤ) ^ 2 -
            ((prefixExpSum α' r : ℤ) ^ 2 + (prefixExpSum β' r : ℤ) ^ 2) := fun r ↦ by
        simp only [α', β', prefixExpSum_sortExpPair_fst, prefixExpSum_sortExpPair_snd]
        linarith [halving_sq_le (prefixExpSum α r) (prefixExpSum β r)]
      have hr₀_ge : 2 ≤ (prefixExpSum α r₀ : ℤ) ^ 2 + (prefixExpSum β r₀ : ℤ) ^ 2 -
          ((prefixExpSum α' r₀ : ℤ) ^ 2 + (prefixExpSum β' r₀ : ℤ) ^ 2) := by
        simp only [α', β', prefixExpSum_sortExpPair_fst, prefixExpSum_sortExpPair_snd]
        linarith [halving_sq_add_two_le_of_dist_ge_two hr₀]
      exact hr₀_ge.trans (Finset.single_le_sum (fun r _ ↦ hterm_nonneg r) (Finset.mem_univ r₀))
    have hAB_diff : (A - B₀) ^ 2 ≤ N := by
      have : (A - B₀) ^ 2 ≤ ((n : ℤ) * d) ^ 2 := by nlinarith
      simpa [N, mul_pow] using this
    have hlin_sq : A ^ 2 + B₀ ^ 2 - (A' ^ 2 + B' ^ 2) ≤ N := by nlinarith [sq_nonneg (A' - B')]
    nlinarith
  · push Not at hgap
    have hsq_eq : ∀ r : Fin n,
        (prefixExpSum α' r : ℤ) ^ 2 + (prefixExpSum β' r : ℤ) ^ 2 =
          (prefixExpSum α r : ℤ) ^ 2 + (prefixExpSum β r : ℤ) ^ 2 := fun r ↦ by
      have hg := hgap r
      simp only [α', β', prefixExpSum_sortExpPair_fst, prefixExpSum_sortExpPair_snd]
      have ha_eq : (prefixExpSum α r + prefixExpSum β r + 1) / 2 =
          max (prefixExpSum α r) (prefixExpSum β r) := by omega
      have hb_eq : (prefixExpSum α r + prefixExpSum β r) / 2 =
          min (prefixExpSum α r) (prefixExpSum β r) := by omega
      rw [ha_eq, hb_eq]
      rcases le_total (prefixExpSum α r) (prefixExpSum β r) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, add_comm]
      · rw [max_eq_left hle, min_eq_right hle]
    have hsum_sq_eq : (∑ r : Fin n, (prefixExpSum α' r : ℤ) ^ 2) +
        (∑ r : Fin n, (prefixExpSum β' r : ℤ) ^ 2) =
        (∑ r : Fin n, (prefixExpSum α r : ℤ) ^ 2) +
        (∑ r : Fin n, (prefixExpSum β r : ℤ) ^ 2) := by
      simp_rw [← Finset.sum_add_distrib, hsq_eq]
    rw [isSortedExpPair_iff_prefixExpSum] at hunsort; push Not at hunsort
    obtain ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := hunsort
    have hr₁_lt : prefixExpSum α r₁ < prefixExpSum β r₁ := by have := hgap r₁; omega
    have hr₂_lt : prefixExpSum β r₂ < prefixExpSum α r₂ := by have := hgap r₂; omega
    have hle_α' : ∀ r : Fin n,
        prefixExpSum α r ≤ prefixExpSum α' r ∧ prefixExpSum β r ≤ prefixExpSum α' r := fun r ↦ by
      have := hgap r; simp only [α', prefixExpSum_sortExpPair_fst]; omega
    have hA_lt : A < A' := by
      refine Finset.sum_lt_sum (fun r _ ↦ by exact_mod_cast (hle_α' r).1)
        ⟨r₁, Finset.mem_univ _, ?_⟩
      have := hgap r₁; simp only [α', prefixExpSum_sortExpPair_fst]
      have hr₁' : prefixExpSum α r₁ < (prefixExpSum α r₁ + prefixExpSum β r₁ + 1) / 2 := by omega
      exact_mod_cast hr₁'
    have hB_lt : B₀ < A' := by
      refine Finset.sum_lt_sum (fun r _ ↦ by exact_mod_cast (hle_α' r).2)
        ⟨r₂, Finset.mem_univ _, ?_⟩
      have := hgap r₂; simp only [α', prefixExpSum_sortExpPair_fst]
      have hr₂' : prefixExpSum β r₂ < (prefixExpSum α r₂ + prefixExpSum β r₂ + 1) / 2 := by omega
      exact_mod_cast hr₂'
    have hsq_strict : A ^ 2 + B₀ ^ 2 < A' ^ 2 + B' ^ 2 := by nlinarith
    have hscaled : (N + 1) * ((∑ r : Fin n, (prefixExpSum α' r : ℤ) ^ 2) +
        ∑ r : Fin n, (prefixExpSum β' r : ℤ) ^ 2) =
        (N + 1) * ((∑ r : Fin n, (prefixExpSum α r : ℤ) ^ 2) +
          ∑ r : Fin n, (prefixExpSum β r : ℤ) ^ 2) := congrArg ((N + 1) * ·) hsum_sq_eq
    linarith

private lemma sum_support_weight_add (d : ℕ) {B : Finset (Fin n →₀ ℕ)} (x y : ↥B →₀ ℕ) :
    (∑ b ∈ (x + y).support, (x + y) b * sortQuadWeight n d b.val) =
      (∑ b ∈ x.support, x b * sortQuadWeight n d b.val) +
        ∑ b ∈ y.support, y b * sortQuadWeight n d b.val :=
  Finsupp.sum_add_index' (f := x) (g := y) (h := fun b m ↦ m * sortQuadWeight n d b.val)
    (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private lemma sum_support_weight_single (d : ℕ) {B : Finset (Fin n →₀ ℕ)} (u : ↥B) :
    (∑ b ∈ (Finsupp.single u (1 : ℕ)).support,
        (Finsupp.single u (1 : ℕ)) b * sortQuadWeight n d b.val) = sortQuadWeight n d u.val :=
  (Finsupp.sum_single_index (a := u) (b := (1 : ℕ))
    (h := fun b m ↦ m * sortQuadWeight n d b.val) (zero_mul _)).trans (one_mul _)

private lemma exists_smaller_weight_of_not_isClique {d : ℕ} {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) {c : ↥B →₀ ℕ}
    (hnot : ¬ (sortedExpGraph B).IsClique (c.support : Set ↥B)) :
    ∃ c' : ↥B →₀ ℕ,
      (∑ b ∈ c'.support, c' b • b.val) = (∑ b ∈ c.support, c b • b.val) ∧
      (∑ b ∈ c'.support, c' b * sortQuadWeight n d b.val) <
        ∑ b ∈ c.support, c b * sortQuadWeight n d b.val := by
  unfold SimpleGraph.IsClique Set.Pairwise at hnot
  push Not at hnot
  obtain ⟨u, hu, v, hv, hne, hnadj⟩ := hnot
  rw [Finset.mem_coe] at hu hv
  have hunsort : ¬ IsSortedExpPair u.val v.val := fun hs ↦ hnadj ⟨hne, hs⟩
  have hle : Finsupp.single u 1 + Finsupp.single v 1 ≤ c := fun x ↦ by
    rw [add_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with hxu hxv hxv
    · exact False.elim (hne (hxu.symm.trans hxv))
    · subst hxu; rw [add_zero]; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)
    · subst hxv; rw [zero_add]; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    · simp
  obtain ⟨c₀, rfl⟩ := exists_add_of_le hle
  let u' : ↥B := ⟨(sortExpPair u.val v.val).1, hB.fst_mem u.property v.property⟩
  let v' : ↥B := ⟨(sortExpPair u.val v.val).2, hB.snd_mem u.property v.property⟩
  refine ⟨Finsupp.single u' 1 + Finsupp.single v' 1 + c₀, ?_, ?_⟩
  · simp only [sum_support_smul_add, sum_support_smul_single]
    dsimp only [u', v']; rw [fst_add_snd_sortExpPair]
  · simp only [sum_support_weight_add, sum_support_weight_single]
    exact Nat.add_lt_add_right
      (sortQuadWeight_sortExpPair_lt (hB.degree_eq u.property) (hB.degree_eq v.property) hunsort) _

private lemma exists_min_weight_same_sum (d : ℕ) {B : Finset (Fin n →₀ ℕ)} (a : ↥B →₀ ℕ) :
    ∃ w : ℕ, ∃ c : ↥B →₀ ℕ,
      (∑ b ∈ c.support, c b • b.val) = (∑ b ∈ a.support, a b • b.val) ∧
      (∑ b ∈ c.support, c b * sortQuadWeight n d b.val) = w :=
  ⟨∑ b ∈ a.support, a b * sortQuadWeight n d b.val, a, rfl, rfl⟩

/-- Minimum-weight representative `a* : ↥B →₀ ℕ` having the same exponent sum as `a`; when
`IsSortableExpFinset d B`, its support is a clique in `sortedExpGraph B`. -/
@[no_expose] noncomputable def cliqueSort (d : ℕ) {B : Finset (Fin n →₀ ℕ)} (a : ↥B →₀ ℕ) :
    ↥B →₀ ℕ := by
  classical exact (Nat.find_spec (exists_min_weight_same_sum d a)).choose

private lemma cliqueSort_spec (d : ℕ) {B : Finset (Fin n →₀ ℕ)} (a : ↥B →₀ ℕ) :
    (∑ b ∈ (cliqueSort d a).support, (cliqueSort d a) b • b.val) =
      (∑ b ∈ a.support, a b • b.val) ∧
    ∀ c : ↥B →₀ ℕ,
      (∑ b ∈ c.support, c b • b.val) = (∑ b ∈ a.support, a b • b.val) →
      (∑ b ∈ (cliqueSort d a).support, (cliqueSort d a) b * sortQuadWeight n d b.val) ≤
        ∑ b ∈ c.support, c b * sortQuadWeight n d b.val := by
  classical
  unfold cliqueSort
  have hspec := (Nat.find_spec (exists_min_weight_same_sum d a)).choose_spec
  refine ⟨hspec.1, fun c hc ↦ ?_⟩
  rw [hspec.2]; exact Nat.find_min' (exists_min_weight_same_sum d a) ⟨c, hc, rfl⟩

/-- `cliqueSort d a` preserves the weighted exponent sum `∑ b, a b • b.1`. -/
@[simp, grind =] theorem sum_smul_cliqueSort (d : ℕ) {B : Finset (Fin n →₀ ℕ)} (a : ↥B →₀ ℕ) :
    (∑ b ∈ (cliqueSort d a).support, (cliqueSort d a) b • b.val) =
      ∑ b ∈ a.support, a b • b.val := (cliqueSort_spec d a).1

/-- For `IsSortableExpFinset d B`, `(cliqueSort d a).support` is a clique in `sortedExpGraph B`. -/
theorem IsSortableExpFinset.isClique_support_cliqueSort {d : ℕ} {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (a : ↥B →₀ ℕ) :
    (sortedExpGraph B).IsClique ((cliqueSort d a).support : Set ↥B) := by
  by_contra hnot
  obtain ⟨c', hc'_sum, hc'_lt⟩ := exists_smaller_weight_of_not_isClique hB hnot
  rw [sum_smul_cliqueSort] at hc'_sum
  exact Nat.not_le_of_gt hc'_lt ((cliqueSort_spec d a).2 c' hc'_sum)

/-- Total `sortQuadWeight` of `cliqueSort d a` is at most that of `a`. -/
theorem sum_sortQuadWeight_cliqueSort_le (d : ℕ) {B : Finset (Fin n →₀ ℕ)} (a : ↥B →₀ ℕ) :
    (∑ b ∈ (cliqueSort d a).support, (cliqueSort d a) b * sortQuadWeight n d b.val) ≤
      ∑ b ∈ a.support, a b * sortQuadWeight n d b.val := (cliqueSort_spec d a).2 a rfl

/-- When `a.support` is not a clique in `sortedExpGraph B`, `cliqueSort d a` has strictly smaller
total `sortQuadWeight` than `a`. -/
theorem IsSortableExpFinset.sum_sortQuadWeight_cliqueSort_lt_of_not_isClique {d : ℕ}
    {B : Finset (Fin n →₀ ℕ)} (hB : IsSortableExpFinset d B) {a : ↥B →₀ ℕ}
    (hnot : ¬ (sortedExpGraph B).IsClique (a.support : Set ↥B)) :
    (∑ b ∈ (cliqueSort d a).support, (cliqueSort d a) b * sortQuadWeight n d b.val) <
      ∑ b ∈ a.support, a b * sortQuadWeight n d b.val := by
  obtain ⟨c', hc'_sum, hc'_lt⟩ := exists_smaller_weight_of_not_isClique hB hnot
  exact lt_of_le_of_lt ((cliqueSort_spec d a).2 c' hc'_sum) hc'_lt

/-- **Existence and uniqueness of clique sorting.** For `IsSortableExpFinset d B` (`1 ≤ d`) and any
`a : ↥B →₀ ℕ`, there exists a unique `a* : ↥B →₀ ℕ` whose support is a clique in `sortedExpGraph B`
and whose exponent sum equals that of `a`. -/
theorem IsSortableExpFinset.existsUnique_isClique_sum_smul_eq {d : ℕ} (hd : 1 ≤ d)
    {B : Finset (Fin n →₀ ℕ)} (hB : IsSortableExpFinset d B) (a : ↥B →₀ ℕ) :
    ∃! aStar : ↥B →₀ ℕ,
      (sortedExpGraph B).IsClique (aStar.support : Set ↥B) ∧
        (∑ b ∈ aStar.support, aStar b • b.val) = ∑ b ∈ a.support, a b • b.val :=
  ⟨cliqueSort d a, ⟨hB.isClique_support_cliqueSort a, sum_smul_cliqueSort d a⟩,
    fun _ ⟨hc, hsum⟩ ↦ eq_of_isClique_of_sum_smul_eq hd hB.1 hc
      (hB.isClique_support_cliqueSort a) (hsum.trans (sum_smul_cliqueSort d a).symm)⟩

/-- **Minimum-weight clique sorting.** Combined existence, uniqueness, weak weight inequality, and
strict weight decrease off cliques for `IsSortableExpFinset d B` (`1 ≤ d`). -/
theorem IsSortableExpFinset.exists_unique_isClique_sum_smul_eq_and_weight_le {d : ℕ} (hd : 1 ≤ d)
    {B : Finset (Fin n →₀ ℕ)} (hB : IsSortableExpFinset d B) (a : ↥B →₀ ℕ) :
    ∃ aStar : ↥B →₀ ℕ,
      ((sortedExpGraph B).IsClique (aStar.support : Set ↥B) ∧
        (∑ b ∈ aStar.support, aStar b • b.val) = ∑ b ∈ a.support, a b • b.val) ∧
      (∀ c : ↥B →₀ ℕ,
        (sortedExpGraph B).IsClique (c.support : Set ↥B) →
        (∑ b ∈ c.support, c b • b.val) = ∑ b ∈ a.support, a b • b.val → c = aStar) ∧
      (∑ b ∈ aStar.support, aStar b * sortQuadWeight n d b.val ≤
        ∑ b ∈ a.support, a b * sortQuadWeight n d b.val) ∧
      (¬ (sortedExpGraph B).IsClique (a.support : Set ↥B) →
        ∑ b ∈ aStar.support, aStar b * sortQuadWeight n d b.val <
          ∑ b ∈ a.support, a b * sortQuadWeight n d b.val) :=
  ⟨cliqueSort d a, ⟨hB.isClique_support_cliqueSort a, sum_smul_cliqueSort d a⟩,
    fun _ hc hsum ↦ eq_of_isClique_of_sum_smul_eq hd hB.1 hc
      (hB.isClique_support_cliqueSort a) (hsum.trans (sum_smul_cliqueSort d a).symm),
    sum_sortQuadWeight_cliqueSort_le d a,
    fun hnot ↦ hB.sum_sortQuadWeight_cliqueSort_lt_of_not_isClique hnot⟩

/-- Strict decrease of `sortQuadWeight 3 3` on `(benchExpU, benchExpV)`. -/
theorem sortQuadWeight_benchExp_lt :
    sortQuadWeight 3 3 benchExpU' + sortQuadWeight 3 3 benchExpV' <
      sortQuadWeight 3 3 benchExpU + sortQuadWeight 3 3 benchExpV := by
  have hU : benchExpU.degree = 3 := by simp [benchExpU_def]
  have hV : benchExpV.degree = 3 := by simp [benchExpV_def]
  simpa [sortExpPair_benchExpU_benchExpV] using
    sortQuadWeight_sortExpPair_lt hU hV not_isSortedExpPair_benchExpU_benchExpV

end CliqueAndWeight

end Finsupp
