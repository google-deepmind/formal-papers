module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card

/-!
# Obtuse Spherical Codes and Rankin's $2d$ Bound

This module develops Rankin's bound for families of nonzero vectors with pairwise nonpositive inner
products (obtuse spherical codes) in finite-dimensional real inner product spaces, together with
set-based finiteness and cardinality corollaries and exact sharpness witnesses realized by the
regular cross-polytope (orthoplex) in `EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations

* `InnerProductSpace.IsPairwiseNonposInner`: predicate stating that `⟪f i, f j⟫_ℝ ≤ 0` for all
  distinct indices `i ≠ j` (`isPairwiseNonposInner_def`, `isPairwiseNonposInner_iff`,
  `IsPairwiseNonposInner.comp_injective`, `IsPairwiseNonposInner.smul_of_nonneg`,
  `IsPairwiseNonposInner.injective_of_ne_zero`,
  `IsPairwiseNonposInner.subsingleton_of_add_smul_eq_zero`,
  `IsPairwiseNonposInner.subsingleton_of_starProjection_eq_zero`).
* `InnerProductSpace.card_le_two_mul_finrank_of_pairwise_inner_nonpos`: Rankin's bound
  `Fintype.card ι ≤ 2 * Module.finrank ℝ V` for any finite family `f : ι → V` of nonzero vectors
  with pairwise nonpositive inner products in a finite-dimensional real inner product space `V`.
* `InnerProductSpace.finite_of_pairwise_inner_nonpos` and
  `InnerProductSpace.ncard_le_two_mul_finrank_of_pairwise_inner_nonpos`: set-based finiteness and
  `S.ncard ≤ 2 * Module.finrank ℝ V` bounds for subsets `S : Set V` with `0 ∉ S` and pairwise
  nonpositive inner products.
* `EuclideanSpace.orthoplexPairwiseNonpos`: the `2 * d` signed standard basis vectors `± e_i` in
  `EuclideanSpace ℝ (Fin d)` (`orthoplexPairwiseNonpos_true`, `orthoplexPairwiseNonpos_false`,
  `orthoplexPairwiseNonpos_ne_zero`, `isPairwiseNonposInner_orthoplexPairwiseNonpos`,
  `orthoplexPairwiseNonpos_injective`).
* `EuclideanSpace.exists_two_mul_pairwise_inner_nonpos`,
  `EuclideanSpace.not_exists_pairwise_inner_nonpos_gt_two_mul`,
  `EuclideanSpace.exists_fin_six_octahedron_pairwise_inner_nonpos`, and
  `EuclideanSpace.not_exists_fin_seven_octahedron_pairwise_inner_nonpos`: optimality of the `2 * d`
  bound in every dimension and the concrete `3`-dimensional octahedral threshold (`6` vs `7`).

## References

* Sahil Gopalkrishna Naik, Edwin Peter Lobo, Samrat Sen, Ramkrishna Patra, Mir Alimuddin, et
  al., *Composition of multipartite quantum systems: perspective from time-like paradigm*,
  arXiv:2107.08675 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace InnerProductSpace

section Seminormed

variable {V ι : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A family `f : ι → V` in a real inner product space has pairwise nonpositive inner products
if `⟪f i, f j⟫_ℝ ≤ 0` for all distinct indices `i ≠ j`. -/
def IsPairwiseNonposInner (f : ι → V) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ⟪f i, f j⟫_ℝ ≤ 0

/-- Definitional unfolding of `InnerProductSpace.IsPairwiseNonposInner`. -/
theorem isPairwiseNonposInner_def (f : ι → V) :
    IsPairwiseNonposInner f ↔ ∀ ⦃i j : ι⦄, i ≠ j → ⟪f i, f j⟫_ℝ ≤ 0 := by
  rfl

/-- Simp and grind characterization of `InnerProductSpace.IsPairwiseNonposInner`. -/
@[simp, grind =]
theorem isPairwiseNonposInner_iff (f : ι → V) :
    IsPairwiseNonposInner f ↔ ∀ i j : ι, i ≠ j → ⟪f i, f j⟫_ℝ ≤ 0 := by
  rfl

/-- Precomposing a family with pairwise nonpositive inner products by an injective map preserves
pairwise nonpositive inner products. -/
theorem IsPairwiseNonposInner.comp_injective {ι' : Type*} {f : ι → V}
    (hf : IsPairwiseNonposInner f) {g : ι' → ι} (hg : Function.Injective g) :
    IsPairwiseNonposInner (f ∘ g) := by
  exact fun _ _ hij ↦ hf (hg.ne hij)

/-- Rescaling each vector of a family with pairwise nonpositive inner products by a nonnegative
real scalar preserves pairwise nonpositive inner products. -/
theorem IsPairwiseNonposInner.smul_of_nonneg {f : ι → V} (hf : IsPairwiseNonposInner f)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsPairwiseNonposInner (fun i ↦ c i • f i) := by
  intro i j hij
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hcc : 0 ≤ c i * c j := mul_nonneg (hc i) (hc j)
  rw [← mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos hcc (hf hij)

end Seminormed

section Normed

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A family of nonzero vectors with pairwise nonpositive inner products is injective. -/
theorem IsPairwiseNonposInner.injective_of_ne_zero {f : ι → V}
    (hf : IsPairwiseNonposInner f) (hne : ∀ i, f i ≠ 0) :
    Function.Injective f := by
  intro i j hij
  by_contra hne_ij
  have hpos : 0 < ⟪f i, f i⟫_ℝ := real_inner_self_pos.mpr (hne i)
  have hle : ⟪f i, f j⟫_ℝ ≤ 0 := hf hne_ij
  rw [← hij] at hle
  linarith

/-- If a family of nonzero vectors with pairwise nonpositive inner products satisfies
`f i + c i • u = 0` with `0 ≤ c i` for every index `i`, then its index type is a subsingleton. -/
theorem IsPairwiseNonposInner.subsingleton_of_add_smul_eq_zero {f : ι → V}
    (hf : IsPairwiseNonposInner f) (hne : ∀ i, f i ≠ 0) (u : V) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hadd : ∀ i, f i + c i • u = 0) :
    Subsingleton ι := by
  refine ⟨fun i j ↦ ?_⟩
  by_contra hij
  have hfi : f i = (-c i) • u := by
    have h := eq_neg_of_add_eq_zero_left (hadd i)
    simpa [neg_smul] using h
  have hfj : f j = (-c j) • u := by
    have h := eq_neg_of_add_eq_zero_left (hadd j)
    simpa [neg_smul] using h
  have hci_ne : c i ≠ 0 := fun hci ↦ by
    have h0 := hadd i
    rw [hci, zero_smul, add_zero] at h0
    exact hne i h0
  have hcj_ne : c j ≠ 0 := fun hcj ↦ by
    have h0 := hadd j
    rw [hcj, zero_smul, add_zero] at h0
    exact hne j h0
  have hu_ne : u ≠ 0 := fun hu ↦ by
    have h0 := hadd i
    rw [hu, smul_zero, add_zero] at h0
    exact hne i h0
  have hci_pos : 0 < c i := lt_of_le_of_ne (hc i) hci_ne.symm
  have hcj_pos : 0 < c j := lt_of_le_of_ne (hc j) hcj_ne.symm
  have hu_pos : 0 < ⟪u, u⟫_ℝ := real_inner_self_pos.mpr hu_ne
  have hinner_pos : 0 < ⟪f i, f j⟫_ℝ := by
    rw [hfi, hfj, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, neg_mul_neg]
    exact mul_pos (mul_pos hci_pos hcj_pos) hu_pos
  exact absurd (hf hij) (not_le_of_gt hinner_pos)

/-- If a family of nonzero vectors with pairwise nonpositive inner products has trivial orthogonal
projection onto `(ℝ ∙ u)ᗮ` and nonpositive inner product with `u` for every index `i`, then its
index type is a subsingleton. -/
theorem IsPairwiseNonposInner.subsingleton_of_starProjection_eq_zero {f : ι → V}
    (hf : IsPairwiseNonposInner f) (hne : ∀ i, f i ≠ 0) (u : V)
    (hproj : ∀ i, (ℝ ∙ u)ᗮ.starProjection (f i) = 0)
    (hnonpos : ∀ i, ⟪f i, u⟫_ℝ ≤ 0) :
    Subsingleton ι := by
  classical
  have hspan : ∀ i, f i ∈ ℝ ∙ u := fun i ↦ by
    have hval := Submodule.starProjection_orthogonal_val (K := ℝ ∙ u) (f i)
    rw [hproj i] at hval
    have heq : f i = (ℝ ∙ u).starProjection (f i) := sub_eq_zero.mp hval.symm
    rw [heq]
    exact Submodule.starProjection_apply_mem (ℝ ∙ u) (f i)
  let a : ι → ℝ := fun i ↦ (Submodule.mem_span_singleton.mp (hspan i)).choose
  have ha : ∀ i, a i • u = f i := fun i ↦ (Submodule.mem_span_singleton.mp (hspan i)).choose_spec
  have hc : ∀ i, 0 ≤ -a i := fun i ↦ by
    by_cases hu : u = 0
    · exfalso
      exact hne i (by rw [← ha i, hu, smul_zero])
    · have hu_pos : 0 < ⟪u, u⟫_ℝ := real_inner_self_pos.mpr hu
      have hi : a i * ⟪u, u⟫_ℝ ≤ 0 := by
        have h := hnonpos i
        rw [← ha i, inner_smul_left, RCLike.conj_to_real] at h
        exact h
      have hai : a i ≤ 0 := nonpos_of_mul_nonpos_left hi hu_pos
      linarith
  refine hf.subsingleton_of_add_smul_eq_zero hne u hc fun i ↦ ?_
  rw [← ha i, neg_smul, add_neg_cancel]

end Normed

section RankinBound

private theorem card_le_two_mul_of_finrank_eq (d : ℕ) :
    ∀ {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [Fintype ι] {f : ι → V}, Module.finrank ℝ V = d →
      (∀ i, f i ≠ 0) → IsPairwiseNonposInner f → Fintype.card ι ≤ 2 * d := by
  induction d with
  | zero =>
    intro V ι _ _ _ _ f hd hne _
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    have hempty : IsEmpty ι := ⟨fun i ↦ hne i (Subsingleton.elim (f i) 0)⟩
    simp
  | succ n ih =>
    intro V ι _ _ _ _ f hd hne hf
    classical
    by_cases hempty : IsEmpty ι
    · simp
    obtain ⟨i₀⟩ := not_isEmpty_iff.mp hempty
    let u : V := ‖f i₀‖⁻¹ • f i₀
    have hnorm0 : ‖f i₀‖ ≠ 0 := norm_ne_zero_iff.mpr (hne i₀)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnorm0]
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    have hu_inner : ⟪u, u⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    let c : ι → ℝ := fun i ↦ -⟪f i, u⟫_ℝ
    let w : ι → V := fun i ↦ f i + c i • u
    have hw_mem : ∀ i, w i ∈ (ℝ ∙ u)ᗮ := fun i ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      dsimp only [w, c]
      rw [inner_add_right, inner_smul_right, hu_inner, real_inner_comm u (f i)]
      ring
    have hw_proj : ∀ i, (ℝ ∙ u)ᗮ.starProjection (f i) = w i := fun i ↦ by
      have hsp : (ℝ ∙ u).starProjection (f i) = (-c i) • u := by
        refine Submodule.eq_starProjection_of_mem_orthogonal'
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)) (hw_mem i) ?_
        dsimp only [w]
        rw [neg_smul]
        abel
      rw [Submodule.starProjection_orthogonal_val, hsp]
      dsimp only [w]
      rw [neg_smul, sub_neg_eq_add]
    have hc_nonneg : ∀ i, i ≠ i₀ → 0 ≤ c i := fun i hi ↦ by
      have hfi0 : ⟪f i, f i₀⟫_ℝ ≤ 0 := hf hi
      have hinv : 0 ≤ ‖f i₀‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
      dsimp only [c, u]
      rw [inner_smul_right]
      linarith [mul_nonpos_of_nonneg_of_nonpos hinv hfi0]
    have hwu : ∀ i, ⟪w i, u⟫_ℝ = 0 := fun i ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hw_mem i)
    have hw_inner : ∀ i j, ⟪w i, w j⟫_ℝ = ⟪f i, f j⟫_ℝ - c i * c j := fun i j ↦ by
      calc ⟪w i, w j⟫_ℝ
          = ⟪w i, f j + c j • u⟫_ℝ := rfl
        _ = ⟪w i, f j⟫_ℝ + c j * ⟪w i, u⟫_ℝ := by rw [inner_add_right, inner_smul_right]
        _ = ⟪f i + c i • u, f j⟫_ℝ := by rw [hwu i, mul_zero, add_zero]
        _ = ⟪f i, f j⟫_ℝ + c i * ⟪u, f j⟫_ℝ := by
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
        _ = ⟪f i, f j⟫_ℝ - c i * c j := by
          rw [real_inner_comm (f j) u]
          dsimp only [c]
          ring
    have hsub₀ : Subsingleton {i : ι // i ≠ i₀ ∧ w i = 0} := by
      let p : ι → Prop := fun i ↦ i ≠ i₀ ∧ w i = 0
      refine (hf.comp_injective
        (Subtype.coe_injective (p := p))).subsingleton_of_starProjection_eq_zero
        (fun k ↦ hne k.val) u (fun k ↦ by dsimp; rw [hw_proj k.val]; exact k.property.2) fun k ↦ ?_
      have hck : 0 ≤ c k.val := hc_nonneg k.val k.property.1
      dsimp only [c] at hck
      dsimp
      linarith
    have hcard₀ : Fintype.card {i : ι // i ≠ i₀ ∧ w i = 0} ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hsub₀
    let g : {i : ι // i ≠ i₀ ∧ w i ≠ 0} → (ℝ ∙ u)ᗮ := fun k ↦ ⟨w k.val, hw_mem k.val⟩
    have hg_ne : ∀ k, g k ≠ 0 := fun k hk ↦ k.property.2 (congrArg Subtype.val hk)
    have hg_nonpos : IsPairwiseNonposInner g := fun k₁ k₂ hk ↦ by
      change ⟪w k₁.val, w k₂.val⟫_ℝ ≤ 0
      rw [hw_inner]
      have h12 : k₁.val ≠ k₂.val := Subtype.coe_ne_coe.mpr hk
      have hf12 : ⟪f k₁.val, f k₂.val⟫_ℝ ≤ 0 := hf h12
      have hc1 : 0 ≤ c k₁.val := hc_nonneg k₁.val k₁.property.1
      have hc2 : 0 ≤ c k₂.val := hc_nonneg k₂.val k₂.property.1
      nlinarith
    have hdim_orth : Module.finrank ℝ (ℝ ∙ u)ᗮ = n := by
      have hadd := (ℝ ∙ u).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton (K := ℝ) hu_ne, hd] at hadd
      omega
    have hcard₁ : Fintype.card {i : ι // i ≠ i₀ ∧ w i ≠ 0} ≤ 2 * n :=
      ih hdim_orth hg_ne hg_nonpos
    have h_erase : (Finset.univ.erase i₀).card + 1 = Fintype.card ι :=
      Finset.card_erase_add_one (Finset.mem_univ i₀)
    have h_split :
        ((Finset.univ.erase i₀).filter (fun i ↦ w i = 0)).card +
          ((Finset.univ.erase i₀).filter (fun i ↦ ¬ w i = 0)).card =
        (Finset.univ.erase i₀).card :=
      Finset.card_filter_add_card_filter_not (s := Finset.univ.erase i₀) (fun i ↦ w i = 0)
    have h_eq₀ :
        ((Finset.univ.erase i₀).filter (fun i ↦ w i = 0)).card =
          Fintype.card {i : ι // i ≠ i₀ ∧ w i = 0} := by
      rw [Fintype.card_subtype]
      congr 1
      ext i
      simp [and_comm]
    have h_eq₁ :
        ((Finset.univ.erase i₀).filter (fun i ↦ ¬ w i = 0)).card =
          Fintype.card {i : ι // i ≠ i₀ ∧ w i ≠ 0} := by
      rw [Fintype.card_subtype]
      congr 1
      ext i
      simp [and_comm]
    omega

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Rankin's obtuse spherical code bound**: any finite family `f : ι → V` of nonzero vectors in a
finite-dimensional real inner product space `V` with pairwise nonpositive inner products satisfies
`Fintype.card ι ≤ 2 * Module.finrank ℝ V`. -/
theorem card_le_two_mul_finrank_of_pairwise_inner_nonpos {ι : Type*} [Fintype ι] {f : ι → V}
    (hne : ∀ i, f i ≠ 0) (hf : IsPairwiseNonposInner f) :
    Fintype.card ι ≤ 2 * Module.finrank ℝ V :=
  card_le_two_mul_of_finrank_eq (Module.finrank ℝ V) rfl hne hf

/-- Any set `S` of nonzero vectors in a finite-dimensional real inner product space `V` with
pairwise nonpositive inner products is finite. -/
theorem finite_of_pairwise_inner_nonpos {S : Set V} (h0 : (0 : V) ∉ S)
    (hS : S.Pairwise fun x y ↦ ⟪x, y⟫_ℝ ≤ 0) :
    S.Finite := by
  by_contra hinf
  obtain ⟨t, ht_sub, ht_card⟩ :=
    (Set.Infinite.exists_subset_card_eq hinf (2 * Module.finrank ℝ V + 1))
  have hne : ∀ x : t, (x : V) ≠ 0 := fun x hx ↦ h0 (ht_sub (hx ▸ x.property))
  have hf : IsPairwiseNonposInner (Subtype.val : t → V) := fun x y hxy ↦
    hS (ht_sub x.property) (ht_sub y.property) (Subtype.coe_ne_coe.mpr hxy)
  have hle := card_le_two_mul_finrank_of_pairwise_inner_nonpos hne hf
  rw [Fintype.card_coe, ht_card] at hle
  omega

/-- Any set `S` of nonzero vectors in a finite-dimensional real inner product space `V` with
pairwise nonpositive inner products satisfies `S.ncard ≤ 2 * Module.finrank ℝ V`. -/
theorem ncard_le_two_mul_finrank_of_pairwise_inner_nonpos {S : Set V} (h0 : (0 : V) ∉ S)
    (hS : S.Pairwise fun x y ↦ ⟪x, y⟫_ℝ ≤ 0) :
    S.ncard ≤ 2 * Module.finrank ℝ V := by
  have hfin : S.Finite := finite_of_pairwise_inner_nonpos h0 hS
  rw [Set.ncard_eq_toFinset_card S hfin, ← Fintype.card_coe hfin.toFinset]
  have hne : ∀ x : hfin.toFinset, (x : V) ≠ 0 := fun x hx ↦
    h0 (hfin.mem_toFinset.mp (hx ▸ x.property))
  have hf : IsPairwiseNonposInner (Subtype.val : hfin.toFinset → V) := fun x y hxy ↦
    hS (hfin.mem_toFinset.mp x.property) (hfin.mem_toFinset.mp y.property)
      (Subtype.coe_ne_coe.mpr hxy)
  exact card_le_two_mul_finrank_of_pairwise_inner_nonpos hne hf

end RankinBound

end InnerProductSpace

namespace EuclideanSpace

/-- The `2 * d` signed standard basis vectors `± e_i` in `EuclideanSpace ℝ (Fin d)`, indexed by
`Fin d × Bool`. -/
noncomputable def orthoplexPairwiseNonpos (d : ℕ) :
    Fin d × Bool → EuclideanSpace ℝ (Fin d)
  | (i, true) => EuclideanSpace.single i 1
  | (i, false) => -EuclideanSpace.single i 1

/-- Evaluation of `EuclideanSpace.orthoplexPairwiseNonpos` on positive-sign indices. -/
@[simp]
theorem orthoplexPairwiseNonpos_true (d : ℕ) (i : Fin d) :
    orthoplexPairwiseNonpos d (i, true) = EuclideanSpace.single i 1 := by
  rfl

/-- Evaluation of `EuclideanSpace.orthoplexPairwiseNonpos` on negative-sign indices. -/
@[simp]
theorem orthoplexPairwiseNonpos_false (d : ℕ) (i : Fin d) :
    orthoplexPairwiseNonpos d (i, false) = -EuclideanSpace.single i 1 := by
  rfl

/-- Every vector in `EuclideanSpace.orthoplexPairwiseNonpos d` is nonzero. -/
theorem orthoplexPairwiseNonpos_ne_zero (d : ℕ) (x : Fin d × Bool) :
    orthoplexPairwiseNonpos d x ≠ 0 := by
  rcases x with ⟨i, b⟩
  cases b
  · simp only [orthoplexPairwiseNonpos_false, neg_ne_zero]
    intro h
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
    simp only [PiLp.single_apply, ↓reduceIte, PiLp.zero_apply] at hi
    exact one_ne_zero hi
  · simp only [orthoplexPairwiseNonpos_true]
    intro h
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
    simp only [PiLp.single_apply, ↓reduceIte, PiLp.zero_apply] at hi
    exact one_ne_zero hi

private lemma inner_single_one_eq_ite (d : ℕ) (a b : Fin d) :
    ⟪(EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin d)),
      EuclideanSpace.single b (1 : ℝ)⟫ = if a = b then (1 : ℝ) else 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp [PiLp.single_apply]

/-- The `2 * d` signed standard basis vectors `EuclideanSpace.orthoplexPairwiseNonpos d` have
pairwise nonpositive inner products. -/
theorem isPairwiseNonposInner_orthoplexPairwiseNonpos (d : ℕ) :
    InnerProductSpace.IsPairwiseNonposInner (orthoplexPairwiseNonpos d) := by
  rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hne
  cases b₁ <;> cases b₂ <;> simp only [orthoplexPairwiseNonpos_true, orthoplexPairwiseNonpos_false,
    inner_neg_left, inner_neg_right, neg_neg, inner_single_one_eq_ite]
  · split_ifs with hij
    · subst hij
      exact absurd rfl hne
    · norm_num
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · split_ifs with hij
    · subst hij
      exact absurd rfl hne
    · norm_num

/-- The indexing `EuclideanSpace.orthoplexPairwiseNonpos d` of the `2 * d` signed basis vectors
is injective. -/
theorem orthoplexPairwiseNonpos_injective (d : ℕ) :
    Function.Injective (orthoplexPairwiseNonpos d) :=
  (isPairwiseNonposInner_orthoplexPairwiseNonpos d).injective_of_ne_zero
    (orthoplexPairwiseNonpos_ne_zero d)

/-- In every dimension `d : ℕ`, there exist `2 * d` nonzero pairwise distinct vectors in
`EuclideanSpace ℝ (Fin d)` with pairwise nonpositive inner products. -/
theorem exists_two_mul_pairwise_inner_nonpos (d : ℕ) :
    ∃ f : Fin (2 * d) → EuclideanSpace ℝ (Fin d),
      Function.Injective f ∧ (∀ i, f i ≠ 0) ∧ InnerProductSpace.IsPairwiseNonposInner f := by
  let e : Fin (2 * d) ≃ Fin d × Bool :=
    (finCongr (mul_comm 2 d)).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongrRight fun _ ↦ finTwoEquiv))
  refine ⟨orthoplexPairwiseNonpos d ∘ e, (orthoplexPairwiseNonpos_injective d).comp e.injective,
    fun i ↦ orthoplexPairwiseNonpos_ne_zero d (e i),
    (isPairwiseNonposInner_orthoplexPairwiseNonpos d).comp_injective e.injective⟩

/-- No family of `n > 2 * d` nonzero vectors in `EuclideanSpace ℝ (Fin d)` has pairwise
nonpositive inner products. -/
theorem not_exists_pairwise_inner_nonpos_gt_two_mul (d n : ℕ) (hn : 2 * d < n) :
    ¬ ∃ f : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ i, f i ≠ 0) ∧ InnerProductSpace.IsPairwiseNonposInner f := by
  rintro ⟨f, hne, hf⟩
  have hcard := InnerProductSpace.card_le_two_mul_finrank_of_pairwise_inner_nonpos hne hf
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  omega

/-- Concrete `3`-dimensional octahedral sharpness witness: there exist `6` nonzero pairwise
distinct vectors in `EuclideanSpace ℝ (Fin 3)` with pairwise nonpositive inner products. -/
theorem exists_fin_six_octahedron_pairwise_inner_nonpos :
    ∃ f : Fin 6 → EuclideanSpace ℝ (Fin 3),
      Function.Injective f ∧ (∀ i, f i ≠ 0) ∧ InnerProductSpace.IsPairwiseNonposInner f :=
  exists_two_mul_pairwise_inner_nonpos 3

/-- Concrete `3`-dimensional octahedral impossibility witness: there do not exist `7` nonzero
vectors in `EuclideanSpace ℝ (Fin 3)` with pairwise nonpositive inner products. -/
theorem not_exists_fin_seven_octahedron_pairwise_inner_nonpos :
    ¬ ∃ f : Fin 7 → EuclideanSpace ℝ (Fin 3),
      (∀ i, f i ≠ 0) ∧ InnerProductSpace.IsPairwiseNonposInner f :=
  not_exists_pairwise_inner_nonpos_gt_two_mul 3 7 (by omega)

end EuclideanSpace
