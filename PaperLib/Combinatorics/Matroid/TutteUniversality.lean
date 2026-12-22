module

public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import PaperLib.Combinatorics.Matroid.TutteSlice

/-!
# Tutte–Grothendieck Universality, Generalized Recipe Theorem, and Enumerative Specializations

Establishes the universal deletion--contraction property of `Matroid.tuttePoly`, the division-free
generalized Tutte--Grothendieck recipe theorem (`Matroid.genTutteEval`,
`Matroid.IsGeneralizedTutteInvariant`, `Matroid.IsTutteGrothendieckInvariant`), enumerative
specializations (`Matroid.baseCount`, `Matroid.totalIndepCount`, `Matroid.spanningCount`),
parallel-element invariance of `Matroid.charPoly`, and non-degenerate and boundary separation
witnesses on uniform matroids.

## Main declarations

- `Matroid.genTutteEval`, `Matroid.IsGeneralizedTutteInvariant`,
  `Matroid.IsTutteGrothendieckInvariant`: division-free recipe evaluation and universality.
- `Matroid.baseCount`, `Matroid.totalIndepCount`, `Matroid.spanningCount`: enumerative Tutte
  specializations and Whitney duality identities.
- `Matroid.charPoly_eq_deleteElem_of_isCircuit_pair`,
  `Matroid.charPoly_restrict_eq_of_forall_isCircuit_pair`: parallel-element reduction of `charPoly`.
- `Matroid.unif_three_four_tuttePoly`, `Matroid.unif_one_four_tuttePoly`: closed-form Tutte
  polynomials on `U_{3,4}` and `U_{1,4}`.
-/

public section

open Set Function
open scoped Matroid

universe u v u'

namespace Matroid

/-! ### 1. Generalized Tutte Evaluation and Universality -/

section GeneralizedTutte

variable {α : Type u} {β : Type u'} {R : Type v} [CommRing R] {M N : Matroid α} {e : α}

private lemma map_finsum_mem_of_finite {γ A B F : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [FunLike F A B] [AddMonoidHomClass F A B] (g : F) {s : Set γ} (hs : s.Finite) (f : γ → A) :
    g (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, g (f x) := (AddMonoidHom.ofClass g).map_finsum_mem f hs

private lemma mul_finsum_mem_of_finite {γ A : Type*} [NonUnitalNonAssocSemiring A]
    {s : Set γ} (hs : s.Finite) (c : A) (f : γ → A) : c * ∑ᶠ x ∈ s, f x = ∑ᶠ x ∈ s, c * f x :=
  map_finsum_mem_of_finite (AddMonoidHom.mulLeft c) hs f

private lemma induction_ncard_ground (P : ∀ M : Matroid α, [M.Finite] → Prop)
    (hbase : ∀ M : Matroid α, [M.Finite] → M.E = ∅ → P M)
    (hstep : ∀ M : Matroid α, [M.Finite] → M.E.Nonempty →
      (∀ N : Matroid α, [N.Finite] → N.E.ncard < M.E.ncard → P N) → P M)
    (M : Matroid α) [M.Finite] : P M := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n → P M from this M.E.ncard M le_rfl
  intro n; induction n with
  | zero => exact fun M _ h0 ↦ hbase M ((ncard_eq_zero M.ground_finite).mp (by omega))
  | succ n ih =>
    intro M _ hle
    rcases eq_or_lt_of_le hle with _ | hlt
    · exact hstep M (nonempty_of_ncard_ne_zero (by omega)) fun N _ _ ↦ ih N (by omega)
    · exact ih M (Nat.lt_succ_iff.mp hlt)

private lemma deleteElem_ncard_lt [M.Finite] (he : e ∈ M.E) : (M ＼ {e}).E.ncard < M.E.ncard := by
  have := ncard_sdiff_singleton_add_one he M.ground_finite; rw [delete_ground]; omega

private lemma contractElem_ncard_lt [M.Finite] (he : e ∈ M.E) : (M ／ {e}).E.ncard < M.E.ncard := by
  have := ncard_sdiff_singleton_add_one he M.ground_finite; rw [contract_ground]; omega

private lemma rk_add_nullity_of_subset [M.Finite] {A : Set α} (hA : A ⊆ M.E) :
    M.rk A + M.nullity A = A.ncard := by
  simpa [inter_eq_self_of_subset_left hA] using
    M.rk_add_nullity (X := A) ((inter_eq_self_of_subset_left hA).symm ▸ M.set_finite A hA)

private lemma rk_insert_coloop_eq (he : M.IsColoop e) {A : Set α} (heA : e ∉ A) [RankFinite M] :
    M.rk (insert e A) = M.rk A + 1 := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' A
  have hb : M.IsBasis' (insert e I) (insert e A) := by
    rw [isBasis'_iff_isBasis_inter_ground, insert_inter_of_mem he.mem_ground]
    exact hI.isBasis_inter_ground.insert_isBasis_insert (he.insert_indep_of_indep hI.indep)
  rw [hb.rk_eq_ncard, hI.rk_eq_ncard,
    ncard_insert_of_notMem (fun h ↦ heA (hI.subset h)) hI.indep.finite]

private lemma corank_deleteElem_of_not_isColoop (hc : ¬ M.IsColoop e) {A : Set α}
    (hA : A ⊆ M.E \ {e}) : (M ＼ {e}).corank A = M.corank A := by
  rw [corank_def, corank_def, deleteElem_rank_eq_of_not_isColoop hc, delete_rk_eq,
    sdiff_singleton_eq_self fun h ↦ (hA h).2 rfl]

private lemma nullity_deleteElem {A : Set α} (hA : A ⊆ M.E \ {e}) :
    (M ＼ {e}).nullity A = M.nullity A := by
  rw [nullity_def, nullity_def, delete_ground, inter_eq_self_of_subset_left hA,
    inter_eq_self_of_subset_left (hA.trans sdiff_subset), delete_rk_eq,
    sdiff_singleton_eq_self fun h ↦ (hA h).2 rfl]

private lemma rk_insert_eq_contractElem_rk [RankFinite M] (hl : M.IsNonloop e) (A : Set α) :
    M.rk (insert e A) = (M ／ {e}).rk A + 1 := by
  have h1 := M.contract_rk_add_rk_eq {e} A
  rw [union_singleton, hl.indep.rk_eq_ncard, ncard_singleton] at h1; omega

private lemma corank_insert_eq_contractElem_corank [RankFinite M] (hl : M.IsNonloop e) (A : Set α) :
    (M ／ {e}).corank A = M.corank (insert e A) := by
  have := rk_insert_eq_contractElem_rk hl A; have := hl.contractElem_rank_add_one_eq
  have := (M ／ {e}).rk_add_corank A; have := M.rk_add_corank (insert e A); omega

private lemma nullity_insert_eq_contractElem_nullity [M.Finite] (hl : M.IsNonloop e) {A : Set α}
    (hA : A ⊆ M.E \ {e}) : (M ／ {e}).nullity A = M.nullity (insert e A) := by
  have := rk_insert_eq_contractElem_rk hl A; have := (M ／ {e}).rk_add_nullity_of_subset hA
  have h3 := M.rk_add_nullity_of_subset (insert_subset hl.mem_ground (hA.trans sdiff_subset))
  rw [ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl) (M.set_finite A (hA.trans sdiff_subset))] at h3
  omega

private lemma nullity_deleteElem_ground_add_one [M.Finite] (he : e ∈ M.E) (hc : ¬ M.IsColoop e) :
    (M ＼ {e}).nullity (M ＼ {e}).E + 1 = M.nullity M.E := by
  have h1 := (M ＼ {e}).rk_add_nullity_of_subset (A := (M ＼ {e}).E) Subset.rfl
  have h2 := M.rk_add_nullity_of_subset (A := M.E) Subset.rfl
  have := ncard_sdiff_singleton_add_one he M.ground_finite
  rw [← delete_ground (M := M) (D := {e})] at this
  rw [rk_ground, deleteElem_rank_eq_of_not_isColoop hc] at h1; rw [rk_ground] at h2; omega

private lemma nullity_contractElem_ground [M.Finite] (hl : M.IsNonloop e) :
    (M ／ {e}).nullity (M ／ {e}).E = M.nullity M.E := by
  have h1 := (M ／ {e}).rk_add_nullity_of_subset (A := (M ／ {e}).E) Subset.rfl
  have h2 := M.rk_add_nullity_of_subset (A := M.E) Subset.rfl
  have := ncard_sdiff_singleton_add_one hl.mem_ground M.ground_finite
  rw [← contract_ground (M := M) (C := {e})] at this
  have := hl.contractElem_rank_add_one_eq; rw [rk_ground] at h1 h2; omega

/-- The division-free generalized Tutte--Grothendieck evaluation at `(a, b, x₀, y₀) : R` on a
matroid `M : Matroid α`:
$$\sum_{A \subseteq E(M)} b^{\mathrm{rk}_M(A)}\, a^{\nu_M(E) - \nu_M(A)}\,
  (x_0 - b)^{c_M(A)}\, (y_0 - a)^{\nu_M(A)}.$$ -/
noncomputable def genTutteEval (a b x₀ y₀ : R) (M : Matroid α) : R :=
  ∑ᶠ A : {A : Set α // A ⊆ M.E}, b ^ M.rk (A : Set α) *
    a ^ (M.nullity M.E - M.nullity (A : Set α)) * (x₀ - b) ^ M.corank (A : Set α) *
    (y₀ - a) ^ M.nullity (A : Set α)

/-- Unfolded definition of `Matroid.genTutteEval`. -/
lemma genTutteEval_def (a b x₀ y₀ : R) (M : Matroid α) :
    M.genTutteEval a b x₀ y₀ = ∑ᶠ A : {A : Set α // A ⊆ M.E}, b ^ M.rk (A : Set α) *
      a ^ (M.nullity M.E - M.nullity (A : Set α)) * (x₀ - b) ^ M.corank (A : Set α) *
      (y₀ - a) ^ M.nullity (A : Set α) := by rw [genTutteEval]

private lemma genTutteEval_eq_finsum_powerset (a b x₀ y₀ : R) (M : Matroid α) :
    M.genTutteEval a b x₀ y₀ = ∑ᶠ A ∈ 𝒫 M.E, b ^ M.rk A *
      a ^ (M.nullity M.E - M.nullity A) * (x₀ - b) ^ M.corank A * (y₀ - a) ^ M.nullity A :=
  (genTutteEval_def a b x₀ y₀ M).trans <| finsum_subtype_eq_finsum_cond
    (f := fun A ↦ b ^ M.rk A * a ^ (M.nullity M.E - M.nullity A) *
      (x₀ - b) ^ M.corank A * (y₀ - a) ^ M.nullity A) (· ⊆ M.E)

/-- Bundled matroid isomorphisms preserve `Matroid.genTutteEval`. -/
theorem Iso.genTutteEval_eq {N : Matroid β} (f : M.Iso N) (a b x₀ y₀ : R) :
    M.genTutteEval a b x₀ y₀ = N.genTutteEval a b x₀ y₀ := by
  rw [genTutteEval_eq_finsum_powerset, genTutteEval_eq_finsum_powerset]
  refine finsum_mem_eq_of_bijOn f.image ⟨fun _ _ ↦ f.image_subset_ground _,
    fun _ hA _ hB h ↦ by rw [← f.symm_image_image hA, h, f.symm_image_image hB],
    fun B hB ↦ ⟨f.symm.image B, f.symm.image_subset_ground B, f.image_symm_image hB⟩⟩ fun A hA ↦ ?_
  have hE := f.nullity_image (X := M.E) Subset.rfl; rw [f.image_ground] at hE
  rw [f.rk_image hA, hE, f.nullity_image hA, f.corank_image hA]

/-- The generalized Tutte evaluation of `emptyOn α` is `1`. -/
@[simp, grind =] theorem emptyOn_genTutteEval (a b x₀ y₀ : R) :
    (emptyOn α).genTutteEval a b x₀ y₀ = 1 := by
  rw [genTutteEval_eq_finsum_powerset, emptyOn_ground, powerset_empty, finsum_mem_singleton,
    rk_empty, nullity_empty, ← emptyOn_ground (α := α), corank_ground]; simp

/-- In any finite matroid `M`, nullity is bounded above on subsets of `M.E` by `M.nullity M.E`. -/
theorem nullity_le_nullity_ground [M.Finite] {A : Set α} (hA : A ⊆ M.E) :
    M.nullity A ≤ M.nullity M.E := by
  have := M.rk_add_nullity_of_subset hA; have h2 := M.rk_add_nullity_of_subset (A := M.E) Subset.rfl
  have hsub := M.rk_submod A (M.E \ A); have := M.rk_le_ncard (X := M.E \ A) M.ground_finite.sdiff
  have hu := ncard_union_eq disjoint_sdiff_right (M.set_finite A hA) M.ground_finite.sdiff
  rw [inter_sdiff_self, union_sdiff_cancel hA, rk_empty, zero_add, rk_ground] at hsub
  rw [rk_ground] at h2; rw [union_sdiff_cancel hA] at hu; omega

private lemma nullity_ground_sub_deleteElem [M.Finite] (he : e ∈ M.E) (hc : ¬ M.IsColoop e)
    {A : Set α} (hA : A ⊆ M.E \ {e}) : M.nullity M.E - M.nullity A =
      ((M ＼ {e}).nullity (M.E \ {e}) - (M ＼ {e}).nullity A) + 1 := by
  have := nullity_deleteElem_ground_add_one he hc
  have hn_le := nullity_le_nullity_ground (M := M ＼ {e}) (by simpa [delete_ground] using hA)
  rw [delete_ground] at this hn_le; rw [nullity_deleteElem hA] at hn_le ⊢; omega

/-- Loop recurrence for `Matroid.genTutteEval`. -/
theorem IsLoop.genTutteEval_eq [M.Finite] (he : M.IsLoop e) (a b x₀ y₀ : R) :
    M.genTutteEval a b x₀ y₀ = y₀ * (M ＼ {e}).genTutteEval a b x₀ y₀ := by
  rw [genTutteEval_eq_finsum_powerset, genTutteEval_eq_finsum_powerset,
    finsum_mem_powerset_sdiff_elem M.ground_finite he.mem_ground,
    ← finsum_mem_add_distrib M.ground_finite.sdiff.powerset, delete_ground,
    mul_finsum_mem_of_finite M.ground_finite.sdiff.powerset]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  have hAE : A ⊆ M.E := hA.trans sdiff_subset; have heA : e ∉ A := fun h ↦ (hA h).2 rfl
  have hrk_ins : M.rk (insert e A) = M.rk A :=
    (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set A) he.mem_ground).mp (he.mem_closure A)
  have hn_ins : M.nullity (insert e A) = M.nullity A + 1 := by
    have := M.rk_add_nullity_of_subset hAE
    have h2 := M.rk_add_nullity_of_subset (insert_subset he.mem_ground hAE)
    rw [ncard_insert_of_notMem heA (M.set_finite A hAE), hrk_ins] at h2; omega
  have hd1 := nullity_ground_sub_deleteElem he.mem_ground he.not_isColoop hA
  have hnd := nullity_deleteElem hA
  have hd2 : M.nullity M.E - M.nullity (insert e A) =
      (M ＼ {e}).nullity (M.E \ {e}) - (M ＼ {e}).nullity A := by
    rw [hn_ins]; omega
  have hc_ins : M.corank (insert e A) = M.corank A := by rw [corank_def, corank_def, hrk_ins]
  rw [hd1, hd2, hrk_ins, hc_ins, hn_ins,
    ← show (M ＼ {e}).rk A = M.rk A by rw [delete_rk_eq, sdiff_singleton_eq_self heA],
    ← corank_deleteElem_of_not_isColoop he.not_isColoop hA, ← hnd, pow_succ, pow_succ]; ring

/-- Coloop recurrence for `Matroid.genTutteEval`. -/
theorem IsColoop.genTutteEval_eq [M.Finite] (he : M.IsColoop e) (a b x₀ y₀ : R) :
    M.genTutteEval a b x₀ y₀ = x₀ * (M ／ {e}).genTutteEval a b x₀ y₀ := by
  rw [genTutteEval_eq_finsum_powerset, genTutteEval_eq_finsum_powerset,
    finsum_mem_powerset_sdiff_elem M.ground_finite he.mem_ground,
    ← finsum_mem_add_distrib M.ground_finite.sdiff.powerset, contract_ground,
    mul_finsum_mem_of_finite M.ground_finite.sdiff.powerset]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  have hAE : A ⊆ M.E := hA.trans sdiff_subset; have heA : e ∉ A := fun h ↦ (hA h).2 rfl
  have hrk_ins : M.rk (insert e A) = M.rk A + 1 := rk_insert_coloop_eq he heA
  have hrk_con : (M ／ {e}).rk A = M.rk A := by
    have := rk_insert_eq_contractElem_rk he.isNonloop A; omega
  have hc_base : M.corank A = (M ／ {e}).corank A + 1 := by
    have := corank_insert_eq_contractElem_corank he.isNonloop A
    have := M.rk_add_corank A; have := M.rk_add_corank (insert e A); omega
  have hn_base : M.nullity A = (M ／ {e}).nullity A := by
    have := nullity_insert_eq_contractElem_nullity he.isNonloop hA
    have := M.rk_add_nullity_of_subset hAE
    have h3 := M.rk_add_nullity_of_subset (insert_subset he.mem_ground hAE)
    rw [ncard_insert_of_notMem heA (M.set_finite A hAE), hrk_ins] at h3; omega
  rw [hrk_ins, ← hrk_con, hc_base, hn_base, show (M ／ {e}).nullity (M.E \ {e}) = M.nullity M.E by
      simpa [contract_ground] using nullity_contractElem_ground he.isNonloop,
    ← corank_insert_eq_contractElem_corank he.isNonloop A,
    ← nullity_insert_eq_contractElem_nullity he.isNonloop hA, pow_succ, pow_succ]; ring

/-- Weighted deletion--contraction recurrence for `Matroid.genTutteEval` at an ordinary element. -/
theorem genTutteEval_eq_add_of_not_isLoop_of_not_isColoop [M.Finite] (he : e ∈ M.E)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) (a b x₀ y₀ : R) :
    M.genTutteEval a b x₀ y₀ =
      a * (M ＼ {e}).genTutteEval a b x₀ y₀ + b * (M ／ {e}).genTutteEval a b x₀ y₀ := by
  have hnl : M.IsNonloop e := isNonloop_of_not_isLoop he hl
  rw [genTutteEval_eq_finsum_powerset, genTutteEval_eq_finsum_powerset,
    genTutteEval_eq_finsum_powerset, finsum_mem_powerset_sdiff_elem M.ground_finite he,
    delete_ground, contract_ground, mul_finsum_mem_of_finite M.ground_finite.sdiff.powerset,
    mul_finsum_mem_of_finite M.ground_finite.sdiff.powerset]
  refine congr_arg₂ (· + ·)
    (finsum_mem_congr rfl fun A hA ↦ ?_) (finsum_mem_congr rfl fun A hA ↦ ?_)
  · rw [nullity_ground_sub_deleteElem he hc hA, ← corank_deleteElem_of_not_isColoop hc hA,
      ← show (M ＼ {e}).rk A = M.rk A by
        rw [delete_rk_eq, sdiff_singleton_eq_self fun h ↦ (hA h).2 rfl],
      ← nullity_deleteElem hA, pow_succ]; ring
  · rw [rk_insert_eq_contractElem_rk hnl A, show (M ／ {e}).nullity (M.E \ {e}) = M.nullity M.E by
        simpa [contract_ground] using nullity_contractElem_ground hnl,
      ← corank_insert_eq_contractElem_corank hnl A, ← nullity_insert_eq_contractElem_nullity hnl hA,
      pow_succ]; ring

/-- Direct-sum multiplicativity of `Matroid.genTutteEval`. -/
@[simp] theorem disjointSum_genTutteEval [M.Finite] [N.Finite] (h : Disjoint M.E N.E)
    (a b x₀ y₀ : R) : (M.disjointSum N h).genTutteEval a b x₀ y₀ =
      M.genTutteEval a b x₀ y₀ * N.genTutteEval a b x₀ y₀ := by
  have : (M.disjointSum N h).Finite :=
    ⟨M.disjointSum_ground_eq (N := N) (h := h) ▸ M.ground_finite.union N.ground_finite⟩
  let term (K : Matroid α) (A : Set α) : R := b ^ K.rk A *
    a ^ (K.nullity K.E - K.nullity A) * (x₀ - b) ^ K.corank A * (y₀ - a) ^ K.nullity A
  rw [genTutteEval_eq_finsum_powerset, genTutteEval_eq_finsum_powerset,
    genTutteEval_eq_finsum_powerset, disjointSum_ground_eq]
  let φ : Set α × Set α → Set α := fun p ↦ p.1 ∪ p.2
  have hbij : BijOn φ (𝒫 M.E ×ˢ 𝒫 N.E) (𝒫 (M.E ∪ N.E)) := by
    refine ⟨fun ⟨_, _⟩ ⟨hA, hB⟩ ↦ union_subset_union hA hB, ?_,
      fun C hC ↦ ⟨(C ∩ M.E, C ∩ N.E), ⟨inter_subset_right, inter_subset_right⟩,
        (inter_union_distrib_left C M.E N.E).symm.trans (inter_eq_self_of_subset_left hC)⟩⟩
    rintro ⟨A₁, B₁⟩ ⟨hA₁, hB₁⟩ ⟨A₂, B₂⟩ ⟨hA₂, hB₂⟩ heq
    dsimp only [φ] at heq
    have hA₁' : A₁ ⊆ M.E := hA₁; have hB₁' : B₁ ⊆ N.E := hB₁
    have hA₂' : A₂ ⊆ M.E := hA₂; have hB₂' : B₂ ⊆ N.E := hB₂
    exact Prod.ext
      (by simpa [union_inter_distrib_right, inter_eq_self_of_subset_left hA₁',
        inter_eq_self_of_subset_left hA₂', (h.symm.mono_left hB₁').inter_eq,
        (h.symm.mono_left hB₂').inter_eq] using congr_arg (· ∩ M.E) heq)
      (by simpa [union_inter_distrib_right, inter_eq_self_of_subset_left hB₁',
        inter_eq_self_of_subset_left hB₂', (h.mono_left hA₁').inter_eq,
        (h.mono_left hA₂').inter_eq] using congr_arg (· ∩ N.E) heq)
  have hnullE : (M.disjointSum N h).nullity (M.E ∪ N.E) = M.nullity M.E + N.nullity N.E := by
    have h1 := (M.disjointSum N h).rk_add_nullity_of_subset (A := (M.disjointSum N h).E) Subset.rfl
    rw [rk_ground, disjointSum_ground_eq, disjointSum_rank M N h,
      ncard_union_eq h M.ground_finite N.ground_finite] at h1
    have := M.rk_add_nullity_of_subset (A := M.E) Subset.rfl
    have := N.rk_add_nullity_of_subset (A := N.E) Subset.rfl; rw [rk_ground] at *; omega
  have hterm : ∀ p ∈ 𝒫 M.E ×ˢ 𝒫 N.E, term M p.1 * term N p.2 =
      b ^ (M.disjointSum N h).rk (φ p) * a ^ ((M.disjointSum N h).nullity (M.E ∪ N.E) -
        (M.disjointSum N h).nullity (φ p)) * (x₀ - b) ^ (M.disjointSum N h).corank (φ p) *
        (y₀ - a) ^ (M.disjointSum N h).nullity (φ p) := by
    rintro ⟨A, B⟩ ⟨hA : A ⊆ M.E, hB : B ⊆ N.E⟩
    have hrk : (M.disjointSum N h).rk (A ∪ B) = M.rk A + N.rk B := by
      rw [disjointSum_rk h (M.isRkFinite_set _) (N.isRkFinite_set _), ← M.rk_inter_ground (A ∪ B),
        ← N.rk_inter_ground (A ∪ B), union_inter_distrib_right, inter_eq_self_of_subset_left hA,
        (h.symm.mono_left hB).inter_eq, union_empty, union_inter_distrib_right,
        (h.mono_left hA).inter_eq, inter_eq_self_of_subset_left hB, empty_union]
    have hcorank : (M.disjointSum N h).corank (A ∪ B) = M.corank A + N.corank B := by
      have := (M.disjointSum N h).rk_add_corank (A ∪ B); have := M.rk_add_corank A
      have := N.rk_add_corank B; have := disjointSum_rank M N h; omega
    have hnull : (M.disjointSum N h).nullity (A ∪ B) = M.nullity A + N.nullity B := by
      have h1 := (M.disjointSum N h).rk_add_nullity_of_subset
        ((union_subset_union hA hB).trans (M.disjointSum_ground_eq (N := N) (h := h)).superset)
      rw [ncard_union_eq (h.mono hA hB) (M.set_finite A hA) (N.set_finite B hB)] at h1
      have := M.rk_add_nullity_of_subset hA; have := N.rk_add_nullity_of_subset hB; omega
    have := M.nullity_le_nullity_ground hA; have := N.nullity_le_nullity_ground hB
    have hdiff : (M.disjointSum N h).nullity (M.E ∪ N.E) - (M.disjointSum N h).nullity (A ∪ B) =
        (M.nullity M.E - M.nullity A) + (N.nullity N.E - N.nullity B) := by omega
    change term M A * term N B = _; dsimp only [term, φ]
    rw [hrk, hdiff, hcorank, hnull, pow_add, pow_add, pow_add, pow_add]; ring
  rw [← finsum_mem_eq_of_bijOn φ hbij hterm,
    finsum_mem_eq_finite_toFinset_sum _ (M.ground_finite.powerset.prod N.ground_finite.powerset),
    show (M.ground_finite.powerset.prod N.ground_finite.powerset).toFinset =
      M.ground_finite.powerset.toFinset ×ˢ N.ground_finite.powerset.toFinset by ext p; simp,
    Finset.sum_product]
  change ∑ x ∈ M.ground_finite.powerset.toFinset, ∑ y ∈ N.ground_finite.powerset.toFinset,
      term M x * term N y = _
  rw [← Finset.sum_mul_sum, ← finsum_mem_eq_finite_toFinset_sum _ M.ground_finite.powerset,
    ← finsum_mem_eq_finite_toFinset_sum _ N.ground_finite.powerset]

/-- Separator multiplicativity of `Matroid.genTutteEval`. -/
theorem IsSeparator.genTutteEval_eq_mul [M.Finite] {S : Set α} (hS : M.IsSeparator S)
    (a b x₀ y₀ : R) : M.genTutteEval a b x₀ y₀ =
      (M ↾ S).genTutteEval a b x₀ y₀ * (M ↾ (M.E \ S)).genTutteEval a b x₀ y₀ := by
  have : (M ↾ S).Finite := ⟨M.ground_finite.subset hS.subset_ground⟩
  have : (M ↾ (M.E \ S)).Finite := ⟨M.ground_finite.subset sdiff_subset⟩
  exact (congr_arg (genTutteEval a b x₀ y₀) hS.eq_disjointSum).trans
    (disjointSum_genTutteEval disjoint_sdiff_right a b x₀ y₀)

/-- Whitney duality for `Matroid.genTutteEval`. -/
theorem dual_genTutteEval [M.Finite] (a b x₀ y₀ : R) :
    M✶.genTutteEval a b x₀ y₀ = M.genTutteEval b a y₀ x₀ := by
  rw [genTutteEval_eq_finsum_powerset, genTutteEval_eq_finsum_powerset, dual_ground]
  refine finsum_mem_eq_of_bijOn (fun A ↦ M.E \ A) ⟨fun _ _ ↦ sdiff_subset,
    fun A hA B hB h ↦ by
      dsimp only at h
      rw [← sdiff_sdiff_cancel_left hA, h, sdiff_sdiff_cancel_left hB],
    fun B hB ↦ ⟨M.E \ B, sdiff_subset, sdiff_sdiff_cancel_left hB⟩⟩ fun A hA ↦ ?_
  have hc := M.dual_corank_eq_nullity_compl hA; have hn := M.dual_nullity_eq_corank_compl hA
  have := M.dual_rk_add_rank hA; have := M.rank_add_dual_rank; have := M✶.rk_add_corank A
  have := M✶.rk_add_nullity_of_subset (dual_ground (M := M) ▸ hA)
  have h5 := M✶.rk_add_nullity_of_subset (A := M✶.E) Subset.rfl; rw [rk_ground, dual_ground] at h5
  have := M.rk_add_nullity_of_subset (sdiff_subset (s := M.E) (t := A))
  have h7 := M.rk_add_nullity_of_subset (A := M.E) Subset.rfl; rw [rk_ground] at h7
  have := M.rk_add_corank (M.E \ A)
  have hcard := ncard_union_eq disjoint_sdiff_right (M.set_finite A hA) M.ground_finite.sdiff
  rw [union_sdiff_cancel hA] at hcard
  rw [show M✶.rk A = M.nullity M.E - M.nullity (M.E \ A) by omega,
    show M✶.nullity M.E - M✶.nullity A = M.rk (M.E \ A) by omega, hc, hn]; ring

/-- Corank--nullity expansion of `MvPolynomial.aeval ![x, y] M.tuttePoly` over `R`. -/
theorem eval_eq_sum_corank_nullity (x y : R) [M.Finite] :
    MvPolynomial.aeval ![x, y] M.tuttePoly = ∑ᶠ A : {A : Set α // A ⊆ M.E},
      (x - 1) ^ M.corank (A : Set α) * (y - 1) ^ M.nullity (A : Set α) := by
  have hdef : M.tuttePoly = ∑ᶠ A ∈ 𝒫 M.E,
      (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A :=
    M.tuttePoly_def.trans <| finsum_subtype_eq_finsum_cond
      (f := fun A ↦ (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A)
      (· ⊆ M.E)
  rw [hdef, map_finsum_mem_of_finite (MvPolynomial.aeval ![x, y]) M.ground_finite.powerset,
    finsum_subtype_eq_finsum_cond (f := fun A ↦ (x - 1) ^ M.corank A * (y - 1) ^ M.nullity A)
      (· ⊆ M.E)]
  exact finsum_mem_congr rfl fun _ _ ↦ by simp

/-- At `a = 1`, `b = 1`, `Matroid.genTutteEval 1 1 x y M` equals
`MvPolynomial.aeval ![x, y] M.tuttePoly`. -/
theorem genTutteEval_one_one [M.Finite] (x y : R) :
    M.genTutteEval 1 1 x y = MvPolynomial.aeval ![x, y] M.tuttePoly := by
  rw [genTutteEval_def, eval_eq_sum_corank_nullity]; exact finsum_congr fun _ ↦ by simp

/-- Division-free scaling law relating `Matroid.genTutteEval` and `Matroid.tuttePoly`. -/
theorem genTutteEval_mul_eq_aeval_tuttePoly [M.Finite] (a b x y : R) :
    M.genTutteEval a b (b * x) (a * y) =
      a ^ M.nullity M.E * b ^ M.rank * MvPolynomial.aeval ![x, y] M.tuttePoly := by
  have hev : MvPolynomial.aeval ![x, y] M.tuttePoly =
      ∑ᶠ A ∈ 𝒫 M.E, (x - 1) ^ M.corank A * (y - 1) ^ M.nullity A :=
    (eval_eq_sum_corank_nullity x y).trans <| finsum_subtype_eq_finsum_cond
      (f := fun A ↦ (x - 1) ^ M.corank A * (y - 1) ^ M.nullity A) (· ⊆ M.E)
  rw [genTutteEval_eq_finsum_powerset, hev, mul_finsum_mem_of_finite M.ground_finite.powerset]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  have hrk := M.rk_add_corank A; have := M.nullity_le_nullity_ground hA
  have hnull : (M.nullity M.E - M.nullity A) + M.nullity A = M.nullity M.E := by omega
  rw [show b * x - b = b * (x - 1) by ring, show a * y - a = a * (y - 1) by ring, mul_pow, mul_pow,
    show b ^ M.rk A * a ^ (M.nullity M.E - M.nullity A) * (b ^ M.corank A * (x - 1) ^ M.corank A) *
      (a ^ M.nullity A * (y - 1) ^ M.nullity A) = (a ^ (M.nullity M.E - M.nullity A) *
      a ^ M.nullity A) * (b ^ M.rk A * b ^ M.corank A) *
      ((x - 1) ^ M.corank A * (y - 1) ^ M.nullity A) by ring, ← pow_add, ← pow_add, hnull, hrk]

/-- Unit-scaling form of the generalized Tutte recipe over any commutative ring `R`. -/
theorem genTutteEval_eq_mul_aeval_tuttePoly_of_isUnit [M.Finite] {a b : R} (ha : IsUnit a)
    (hb : IsUnit b) (x₀ y₀ : R) : M.genTutteEval a b x₀ y₀ = a ^ M.nullity M.E * b ^ M.rank *
      MvPolynomial.aeval ![((hb.unit⁻¹ : Rˣ) : R) * x₀, ((ha.unit⁻¹ : Rˣ) : R) * y₀]
        M.tuttePoly := by
  have hx : b * (((hb.unit⁻¹ : Rˣ) : R) * x₀) = x₀ := by rw [← mul_assoc, hb.mul_val_inv, one_mul]
  have hy : a * (((ha.unit⁻¹ : Rˣ) : R) * y₀) = y₀ := by rw [← mul_assoc, ha.mul_val_inv, one_mul]
  simpa [hx, hy] using genTutteEval_mul_eq_aeval_tuttePoly a b
    (((hb.unit⁻¹ : Rˣ) : R) * x₀) (((ha.unit⁻¹ : Rˣ) : R) * y₀) (M := M)

/-- Field-division form of the generalized Tutte recipe over any field `K` (`a ≠ 0`, `b ≠ 0`). -/
theorem genTutteEval_eq_mul_aeval_tuttePoly_div {K : Type*} [Field K] {M : Matroid α} [M.Finite]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (x₀ y₀ : K) : M.genTutteEval a b x₀ y₀ =
      a ^ M.nullity M.E * b ^ M.rank * MvPolynomial.aeval ![x₀ / b, y₀ / a] M.tuttePoly := by
  simpa [mul_div_cancel₀ _ hb, mul_div_cancel₀ _ ha] using
    genTutteEval_mul_eq_aeval_tuttePoly a b (x₀ / b) (y₀ / a) (M := M)

/-- `M.charPoly` equals `M.genTutteEval 1 (-1) (Polynomial.X - 1) 0`. -/
theorem charPoly_eq_genTutteEval [M.Finite] :
    M.charPoly = M.genTutteEval 1 (-1) (Polynomial.X - 1) 0 := by
  have hcp : M.charPoly =
      ∑ᶠ A ∈ 𝒫 M.E, (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ M.corank A :=
    M.charPoly_def.trans <| finsum_subtype_eq_finsum_cond
      (f := fun A ↦ (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ M.corank A) (· ⊆ M.E)
  rw [hcp, genTutteEval_eq_finsum_powerset]; refine finsum_mem_congr rfl fun A hA ↦ ?_
  rw [one_pow, mul_one, sub_neg_eq_add, sub_add_cancel, zero_sub,
    ← M.rk_add_nullity_of_subset hA, pow_add]; ring

end GeneralizedTutte

section InvariantDefs

/-- A generalized Tutte--Grothendieck invariant with parameters `(a, b, x₀, y₀) : R` on finite
matroids over `α`. -/
structure IsGeneralizedTutteInvariant {α : Type u} {R : Type v} [CommRing R]
    (a b x₀ y₀ : R) (F : ∀ M : Matroid α, [M.Finite] → R) : Prop where
  /-- Normalization on the empty matroid: `F (emptyOn α) = 1`. -/
  emptyOn_eq : F (emptyOn α) = 1
  /-- Isomorphism invariance on `Matroid α`. -/
  iso_eq : ∀ {M N : Matroid α} [M.Finite] [N.Finite], M.Iso N → F M = F N
  /-- Loop recurrence: `F M = y₀ * F (M ＼ {e})`. -/
  isLoop_eq : ∀ {M : Matroid α} [M.Finite] {e : α}, M.IsLoop e → F M = y₀ * F (M ＼ {e})
  /-- Coloop recurrence: `F M = x₀ * F (M ／ {e})`. -/
  isColoop_eq : ∀ {M : Matroid α} [M.Finite] {e : α}, M.IsColoop e → F M = x₀ * F (M ／ {e})
  /-- Weighted deletion--contraction recurrence on ordinary elements. -/
  delete_add_contract : ∀ {M : Matroid α} [M.Finite] {e : α},
    e ∈ M.E → ¬ M.IsLoop e → ¬ M.IsColoop e → F M = a * F (M ＼ {e}) + b * F (M ／ {e})

/-- A `(x, y)`-Tutte--Grothendieck invariant on finite matroids over `α` with values in `R`. -/
structure IsTutteGrothendieckInvariant {α : Type u} {R : Type v} [CommRing R]
    (x y : R) (F : ∀ M : Matroid α, [M.Finite] → R) : Prop where
  /-- Normalization on the empty matroid: `F (emptyOn α) = 1`. -/
  emptyOn_eq : F (emptyOn α) = 1
  /-- Isomorphism invariance on `Matroid α`. -/
  iso_eq : ∀ {M N : Matroid α} [M.Finite] [N.Finite], M.Iso N → F M = F N
  /-- Loop recurrence: `F M = y * F (M ＼ {e})`. -/
  isLoop_eq : ∀ {M : Matroid α} [M.Finite] {e : α}, M.IsLoop e → F M = y * F (M ＼ {e})
  /-- Coloop recurrence: `F M = x * F (M ／ {e})`. -/
  isColoop_eq : ∀ {M : Matroid α} [M.Finite] {e : α}, M.IsColoop e → F M = x * F (M ／ {e})
  /-- Deletion--contraction recurrence on ordinary elements. -/
  delete_add_contract : ∀ {M : Matroid α} [M.Finite] {e : α},
    e ∈ M.E → ¬ M.IsLoop e → ¬ M.IsColoop e → F M = F (M ＼ {e}) + F (M ／ {e})

end InvariantDefs

section TutteRecipe

variable {α : Type u} {R : Type v} [CommRing R]

/-- **Recurrence universality for `Matroid.genTutteEval`**: any function satisfying the four
recurrences for `(a, b, x₀, y₀)` agrees with `M.genTutteEval a b x₀ y₀`. -/
theorem eq_genTutteEval_of_recurrence {a b x₀ y₀ : R} (F : ∀ M : Matroid α, [M.Finite] → R)
    (hempty : F (emptyOn α) = 1)
    (hloop : ∀ {M : Matroid α} [M.Finite] {e : α}, M.IsLoop e → F M = y₀ * F (M ＼ {e}))
    (hcoloop : ∀ {M : Matroid α} [M.Finite] {e : α}, M.IsColoop e → F M = x₀ * F (M ／ {e}))
    (hord : ∀ {M : Matroid α} [M.Finite] {e : α},
      e ∈ M.E → ¬ M.IsLoop e → ¬ M.IsColoop e → F M = a * F (M ＼ {e}) + b * F (M ／ {e}))
    (M : Matroid α) [M.Finite] : F M = M.genTutteEval a b x₀ y₀ := by
  refine induction_ncard_ground (fun M _ ↦ F M = M.genTutteEval a b x₀ y₀)
    (fun M _ hE ↦ by
      obtain rfl : M = emptyOn α := ground_eq_empty_iff.mp hE
      rw [hempty, emptyOn_genTutteEval])
    (fun M _ ⟨e, he⟩ ih ↦ ?_) M
  by_cases hl : M.IsLoop e
  · rw [hloop hl, hl.genTutteEval_eq, ih (M ＼ {e}) (deleteElem_ncard_lt he)]
  · by_cases hc : M.IsColoop e
    · rw [hcoloop hc, hc.genTutteEval_eq, ih (M ／ {e}) (contractElem_ncard_lt he)]
    · rw [hord he hl hc, genTutteEval_eq_add_of_not_isLoop_of_not_isColoop he hl hc,
        ih (M ＼ {e}) (deleteElem_ncard_lt he), ih (M ／ {e}) (contractElem_ncard_lt he)]

/-- Construct `IsGeneralizedTutteInvariant` from the four deletion--contraction recurrences
alone. -/
theorem IsGeneralizedTutteInvariant.of_recurrence {a b x₀ y₀ : R}
    (F : ∀ M : Matroid α, [M.Finite] → R) (hempty : F (emptyOn α) = 1)
    (hloop : ∀ {M : Matroid α} [M.Finite] {e : α}, M.IsLoop e → F M = y₀ * F (M ＼ {e}))
    (hcoloop : ∀ {M : Matroid α} [M.Finite] {e : α}, M.IsColoop e → F M = x₀ * F (M ／ {e}))
    (hord : ∀ {M : Matroid α} [M.Finite] {e : α},
      e ∈ M.E → ¬ M.IsLoop e → ¬ M.IsColoop e → F M = a * F (M ＼ {e}) + b * F (M ／ {e})) :
    IsGeneralizedTutteInvariant a b x₀ y₀ F :=
  ⟨hempty, fun f ↦ by
    rw [eq_genTutteEval_of_recurrence F hempty hloop hcoloop hord _,
      eq_genTutteEval_of_recurrence F hempty hloop hcoloop hord _, f.genTutteEval_eq],
    hloop, hcoloop, hord⟩

/-- Every generalized Tutte--Grothendieck invariant agrees with `Matroid.genTutteEval`. -/
theorem IsGeneralizedTutteInvariant.eq_genTutteEval {a b x₀ y₀ : R}
    {F : ∀ M : Matroid α, [M.Finite] → R} (hF : IsGeneralizedTutteInvariant a b x₀ y₀ F)
    (M : Matroid α) [M.Finite] : F M = M.genTutteEval a b x₀ y₀ :=
  eq_genTutteEval_of_recurrence F hF.emptyOn_eq hF.isLoop_eq hF.isColoop_eq hF.delete_add_contract M

/-- Division-free **Generalized Tutte Recipe Theorem**: when `x₀ = b * x` and `y₀ = a * y`,
`F M = a ^ M.nullity M.E * b ^ M.rank * MvPolynomial.aeval ![x, y] M.tuttePoly`. -/
theorem IsGeneralizedTutteInvariant.eq_mul_aeval_tuttePoly {a b x y : R}
    {F : ∀ M : Matroid α, [M.Finite] → R} (hF : IsGeneralizedTutteInvariant a b (b * x) (a * y) F)
    (M : Matroid α) [M.Finite] :
    F M = a ^ M.nullity M.E * b ^ M.rank * MvPolynomial.aeval ![x, y] M.tuttePoly := by
  rw [hF.eq_genTutteEval M, genTutteEval_mul_eq_aeval_tuttePoly]

/-- Unit-scaling form of the Generalized Tutte Recipe Theorem over any commutative ring `R`. -/
theorem IsGeneralizedTutteInvariant.eq_mul_aeval_tuttePoly_of_isUnit {a b x₀ y₀ : R}
    {F : ∀ M : Matroid α, [M.Finite] → R} (hF : IsGeneralizedTutteInvariant a b x₀ y₀ F)
    (ha : IsUnit a) (hb : IsUnit b) (M : Matroid α) [M.Finite] :
    F M = a ^ M.nullity M.E * b ^ M.rank * MvPolynomial.aeval
      ![((hb.unit⁻¹ : Rˣ) : R) * x₀, ((ha.unit⁻¹ : Rˣ) : R) * y₀] M.tuttePoly := by
  rw [hF.eq_genTutteEval M, genTutteEval_eq_mul_aeval_tuttePoly_of_isUnit ha hb]

/-- Field form of the Generalized Tutte Recipe Theorem over any field `K` (`a ≠ 0`, `b ≠ 0`). -/
theorem IsGeneralizedTutteInvariant.eq_mul_aeval_tuttePoly_div {K : Type*} [Field K]
    {a b x₀ y₀ : K} {F : ∀ M : Matroid α, [M.Finite] → K}
    (hF : IsGeneralizedTutteInvariant a b x₀ y₀ F) (ha : a ≠ 0) (hb : b ≠ 0)
    (M : Matroid α) [M.Finite] :
    F M = a ^ M.nullity M.E * b ^ M.rank * MvPolynomial.aeval ![x₀ / b, y₀ / a] M.tuttePoly := by
  rw [hF.eq_genTutteEval M, genTutteEval_eq_mul_aeval_tuttePoly_div ha hb]

/-- Direct-sum multiplicativity of any generalized Tutte--Grothendieck invariant. -/
theorem IsGeneralizedTutteInvariant.disjointSum_eq {a b x₀ y₀ : R}
    {F : ∀ M : Matroid α, [M.Finite] → R} (hF : IsGeneralizedTutteInvariant a b x₀ y₀ F)
    (M N : Matroid α) [M.Finite] [N.Finite] (h : Disjoint M.E N.E) :
    have : (M.disjointSum N h).Finite :=
      ⟨M.disjointSum_ground_eq (N := N) (h := h) ▸ M.ground_finite.union N.ground_finite⟩
    F (M.disjointSum N h) = F M * F N := by
  have : (M.disjointSum N h).Finite :=
    ⟨M.disjointSum_ground_eq (N := N) (h := h) ▸ M.ground_finite.union N.ground_finite⟩
  change F (M.disjointSum N h) = F M * F N
  rw [hF.eq_genTutteEval, hF.eq_genTutteEval M, hF.eq_genTutteEval N, disjointSum_genTutteEval]

/-- Separator multiplicativity of any generalized Tutte--Grothendieck invariant. -/
theorem IsGeneralizedTutteInvariant.isSeparator_eq_mul {a b x₀ y₀ : R}
    {F : ∀ M : Matroid α, [M.Finite] → R} (hF : IsGeneralizedTutteInvariant a b x₀ y₀ F)
    {M : Matroid α} [M.Finite] {S : Set α} (hS : M.IsSeparator S) :
    have : (M ↾ S).Finite := ⟨M.ground_finite.subset hS.subset_ground⟩
    have : (M ↾ (M.E \ S)).Finite := ⟨M.ground_finite.subset sdiff_subset⟩
    F M = F (M ↾ S) * F (M ↾ (M.E \ S)) := by
  have : (M ↾ S).Finite := ⟨M.ground_finite.subset hS.subset_ground⟩
  have : (M ↾ (M.E \ S)).Finite := ⟨M.ground_finite.subset sdiff_subset⟩
  change F M = F (M ↾ S) * F (M ↾ (M.E \ S))
  rw [hF.eq_genTutteEval M, hF.eq_genTutteEval (M ↾ S), hF.eq_genTutteEval (M ↾ (M.E \ S)),
    hS.genTutteEval_eq_mul]

/-- `Matroid.genTutteEval a b x₀ y₀` is a generalized Tutte--Grothendieck invariant. -/
theorem genTutteEval_isGeneralizedTutteInvariant (a b x₀ y₀ : R) :
    IsGeneralizedTutteInvariant a b x₀ y₀ (fun (M : Matroid α) _ ↦ M.genTutteEval a b x₀ y₀) :=
  ⟨emptyOn_genTutteEval a b x₀ y₀, fun f ↦ f.genTutteEval_eq a b x₀ y₀,
    fun he ↦ he.genTutteEval_eq a b x₀ y₀, fun he ↦ he.genTutteEval_eq a b x₀ y₀,
    fun he hl hc ↦ genTutteEval_eq_add_of_not_isLoop_of_not_isColoop he hl hc a b x₀ y₀⟩

/-- `Matroid.charPoly` is a generalized Tutte--Grothendieck invariant with parameters
`(1, -1, Polynomial.X - 1, 0)`. -/
theorem charPoly_isGeneralizedTutteInvariant :
    IsGeneralizedTutteInvariant (α := α) (1 : Polynomial ℤ) (-1) (Polynomial.X - 1) 0
      (fun M _ ↦ M.charPoly) :=
  ⟨emptyOn_charPoly, fun f ↦ f.charPoly_eq, fun he ↦ by rw [he.charPoly_eq_zero, zero_mul],
    fun he ↦ he.charPoly_eq,
    fun he hl hc ↦ by rw [charPoly_eq_sub_of_not_isLoop_of_not_isColoop he hl hc]; ring⟩

/-- Every `(x, y)`-Tutte--Grothendieck invariant is a generalized Tutte invariant with
`(a, b, x₀, y₀) = (1, 1, x, y)`. -/
theorem IsTutteGrothendieckInvariant.toGeneralized {x y : R}
    {F : ∀ M : Matroid α, [M.Finite] → R} (hF : IsTutteGrothendieckInvariant x y F) :
    IsGeneralizedTutteInvariant 1 1 x y F :=
  ⟨hF.emptyOn_eq, hF.iso_eq, hF.isLoop_eq, hF.isColoop_eq,
    fun he hl hc ↦ by simpa only [one_mul] using hF.delete_add_contract he hl hc⟩

/-- Equivalence between `IsTutteGrothendieckInvariant x y F` and
`IsGeneralizedTutteInvariant 1 1 x y F`. -/
theorem isTutteGrothendieckInvariant_iff_isGeneralizedTutteInvariant (x y : R)
    (F : ∀ M : Matroid α, [M.Finite] → R) :
    IsTutteGrothendieckInvariant x y F ↔ IsGeneralizedTutteInvariant 1 1 x y F :=
  ⟨IsTutteGrothendieckInvariant.toGeneralized, fun h ↦ ⟨h.emptyOn_eq, h.iso_eq, h.isLoop_eq,
    h.isColoop_eq, fun he hl hc ↦ by simpa only [one_mul] using h.delete_add_contract he hl hc⟩⟩

/-- Construct `IsTutteGrothendieckInvariant` from the four deletion--contraction recurrences
alone. -/
theorem IsTutteGrothendieckInvariant.of_recurrence {x y : R} (F : ∀ M : Matroid α, [M.Finite] → R)
    (hempty : F (emptyOn α) = 1)
    (hloop : ∀ {M : Matroid α} [M.Finite] {e : α}, M.IsLoop e → F M = y * F (M ＼ {e}))
    (hcoloop : ∀ {M : Matroid α} [M.Finite] {e : α}, M.IsColoop e → F M = x * F (M ／ {e}))
    (hord : ∀ {M : Matroid α} [M.Finite] {e : α},
      e ∈ M.E → ¬ M.IsLoop e → ¬ M.IsColoop e → F M = F (M ＼ {e}) + F (M ／ {e})) :
    IsTutteGrothendieckInvariant x y F :=
  (isTutteGrothendieckInvariant_iff_isGeneralizedTutteInvariant x y F).mpr <|
    IsGeneralizedTutteInvariant.of_recurrence F hempty hloop hcoloop
      (fun he hl hc ↦ by simpa only [one_mul] using hord he hl hc)

private lemma of_disjointSum_step {F : ∀ M : Matroid α, [M.Finite] → R}
    (hiso : ∀ {M N : Matroid α} [M.Finite] [N.Finite], M.Iso N → F M = F N)
    (hsum : ∀ {M N : Matroid α} [M.Finite] [N.Finite] (h : Disjoint M.E N.E),
      have : (M.disjointSum N h).Finite :=
        ⟨M.disjointSum_ground_eq (N := N) (h := h) ▸ M.ground_finite.union N.ground_finite⟩
      F (M.disjointSum N h) = F M * F N)
    {M K M' : Matroid α} [M.Finite] [K.Finite] [M'.Finite] {e : α} {v : R}
    (hsep : M.IsSeparator {e}) (hres : M ↾ ({e} : Set α) = K)
    (hcompl : M ↾ (M.E \ {e}) = M') (hv : F K = v) : F M = v * F M' := by
  have eq_of {A B : Matroid α} [A.Finite] [B.Finite] (h : A = B) : F A = F B :=
    hiso (h ▸ Iso.refl _)
  have h1 : (M ↾ ({e} : Set α)).Finite := ⟨finite_singleton e⟩
  have h2 : (M ↾ (M.E \ {e})).Finite := ⟨M.ground_finite.sdiff⟩
  have hdisj : Disjoint (M ↾ ({e} : Set α)).E (M ↾ (M.E \ {e})).E := by simp
  have : ((M ↾ ({e} : Set α)).disjointSum (M ↾ (M.E \ {e})) hdisj).Finite :=
    ⟨by rw [disjointSum_ground_eq]; exact h1.ground_finite.union h2.ground_finite⟩
  rw [eq_of hsep.eq_disjointSum, hsum hdisj, eq_of hres, eq_of hcompl, hv]

/-- Brylawski's direct-sum characterization of Tutte--Grothendieck invariants. -/
theorem IsTutteGrothendieckInvariant.of_disjointSum {x y : R}
    (F : ∀ M : Matroid α, [M.Finite] → R) (hempty : F (emptyOn α) = 1)
    (hiso : ∀ {M N : Matroid α} [M.Finite] [N.Finite], M.Iso N → F M = F N)
    (hsum : ∀ {M N : Matroid α} [M.Finite] [N.Finite] (h : Disjoint M.E N.E),
      have : (M.disjointSum N h).Finite :=
        ⟨M.disjointSum_ground_eq (N := N) (h := h) ▸ M.ground_finite.union N.ground_finite⟩
      F (M.disjointSum N h) = F M * F N)
    (hfree : ∀ e : α, have : (freeOn ({e} : Set α)).Finite := ⟨finite_singleton e⟩;
      F (freeOn {e}) = x)
    (hloopy : ∀ e : α, have : (loopyOn ({e} : Set α)).Finite := ⟨finite_singleton e⟩;
      F (loopyOn {e}) = y)
    (hord : ∀ {M : Matroid α} [M.Finite] {e : α},
      e ∈ M.E → ¬ M.IsLoop e → ¬ M.IsColoop e → F M = F (M ＼ {e}) + F (M ／ {e})) :
    IsTutteGrothendieckInvariant x y F where
  emptyOn_eq := hempty; iso_eq := hiso; delete_add_contract := hord
  isLoop_eq {M} _ e he := by
    have : (loopyOn ({e} : Set α)).Finite := ⟨finite_singleton e⟩
    have : (M ↾ ({e} : Set α)).Finite := ⟨finite_singleton e⟩
    have hres : M ↾ ({e} : Set α) = loopyOn {e} := by
      refine ext_indep rfl fun I hI ↦ ?_
      rw [restrict_ground_eq] at hI
      rw [restrict_indep_iff, loopyOn_indep_iff, and_iff_left hI]
      exact ⟨fun hI' ↦ by_contra fun hne ↦ let ⟨z, hz⟩ := ne_empty_iff_nonempty.mp hne
        he.not_indep_of_mem (mem_singleton_iff.mp (hI hz) ▸ hz) hI',
        fun hI' ↦ hI'.symm ▸ M.empty_indep⟩
    exact of_disjointSum_step hiso hsum he.isSeparator_singleton hres
      (delete_eq_restrict M {e}).symm (hloopy e)
  isColoop_eq {M} _ e he := by
    have : (freeOn ({e} : Set α)).Finite := ⟨finite_singleton e⟩
    have : (M ↾ ({e} : Set α)).Finite := ⟨finite_singleton e⟩
    have hres : M ↾ ({e} : Set α) = freeOn {e} := by
      refine ext_indep rfl fun I hI ↦ ?_
      rw [restrict_ground_eq] at hI
      rw [restrict_indep_iff, freeOn_indep_iff, and_iff_left hI]
      exact ⟨fun _ ↦ hI, fun _ ↦ he.isNonloop.indep.subset hI⟩
    exact of_disjointSum_step hiso hsum he.isSeparator_singleton hres
      (by rw [← delete_eq_restrict, contract_eq_delete_of_subset_coloops
        (singleton_subset_iff.mpr he)]) (hfree e)

/-- **Tutte--Grothendieck Universality Theorem**: every `(x, y)`-Tutte--Grothendieck invariant
agrees with `MvPolynomial.aeval ![x, y] M.tuttePoly` on every finite matroid `M`. -/
theorem IsTutteGrothendieckInvariant.eq_aeval_tuttePoly {x y : R}
    {F : ∀ M : Matroid α, [M.Finite] → R} (hF : IsTutteGrothendieckInvariant x y F)
    (M : Matroid α) [M.Finite] : F M = MvPolynomial.aeval ![x, y] M.tuttePoly := by
  rw [hF.toGeneralized.eq_genTutteEval M, genTutteEval_one_one]

/-- **Tutte--Grothendieck Recurrence Universality**: any function satisfying the empty, loop,
coloop, and ordinary deletion--contraction recurrences equals
`MvPolynomial.aeval ![x, y] M.tuttePoly`. -/
theorem eq_aeval_tuttePoly_of_recurrence {x y : R} (F : ∀ M : Matroid α, [M.Finite] → R)
    (hempty : F (emptyOn α) = 1)
    (hloop : ∀ {M : Matroid α} [M.Finite] {e : α}, M.IsLoop e → F M = y * F (M ＼ {e}))
    (hcoloop : ∀ {M : Matroid α} [M.Finite] {e : α}, M.IsColoop e → F M = x * F (M ／ {e}))
    (hord : ∀ {M : Matroid α} [M.Finite] {e : α},
      e ∈ M.E → ¬ M.IsLoop e → ¬ M.IsColoop e → F M = F (M ＼ {e}) + F (M ／ {e}))
    (M : Matroid α) [M.Finite] : F M = MvPolynomial.aeval ![x, y] M.tuttePoly :=
  (IsTutteGrothendieckInvariant.of_recurrence F hempty hloop hcoloop hord).eq_aeval_tuttePoly M

/-- Direct-sum multiplicativity of any Tutte--Grothendieck invariant. -/
theorem IsTutteGrothendieckInvariant.disjointSum_eq {x y : R}
    {F : ∀ M : Matroid α, [M.Finite] → R} (hF : IsTutteGrothendieckInvariant x y F)
    (M N : Matroid α) [M.Finite] [N.Finite] (h : Disjoint M.E N.E) :
    have : (M.disjointSum N h).Finite :=
      ⟨M.disjointSum_ground_eq (N := N) (h := h) ▸ M.ground_finite.union N.ground_finite⟩
    F (M.disjointSum N h) = F M * F N := hF.toGeneralized.disjointSum_eq M N h

/-- Separator multiplicativity of any Tutte--Grothendieck invariant. -/
theorem IsTutteGrothendieckInvariant.isSeparator_eq_mul {x y : R}
    {F : ∀ M : Matroid α, [M.Finite] → R} (hF : IsTutteGrothendieckInvariant x y F)
    {M : Matroid α} [M.Finite] {S : Set α} (hS : M.IsSeparator S) :
    have : (M ↾ S).Finite := ⟨M.ground_finite.subset hS.subset_ground⟩
    have : (M ↾ (M.E \ S)).Finite := ⟨M.ground_finite.subset sdiff_subset⟩
    F M = F (M ↾ S) * F (M ↾ (M.E \ S)) := hF.toGeneralized.isSeparator_eq_mul hS

/-- `MvPolynomial.aeval ![x, y] M.tuttePoly` is a Tutte--Grothendieck invariant. -/
theorem aeval_tuttePoly_isTutteGrothendieckInvariant (x y : R) :
    IsTutteGrothendieckInvariant (α := α) x y (fun M _ ↦ MvPolynomial.aeval ![x, y] M.tuttePoly) :=
  ⟨by rw [emptyOn_tuttePoly, map_one], fun f ↦ by rw [f.tuttePoly_eq],
    fun he ↦ by rw [he.tuttePoly_eq, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_fin_one],
    fun he ↦ by rw [he.tuttePoly_eq, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero],
    fun he hl hc ↦ by rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc, map_add]⟩

/-- `Matroid.tuttePoly` is the universal `(X 0, X 1)`-Tutte--Grothendieck invariant. -/
theorem tuttePoly_isTutteGrothendieckInvariant :
    IsTutteGrothendieckInvariant (α := α) (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
      (MvPolynomial.X 1) (fun M _ ↦ M.tuttePoly) :=
  ⟨emptyOn_tuttePoly, fun f ↦ f.tuttePoly_eq, fun he ↦ he.tuttePoly_eq, fun he ↦ he.tuttePoly_eq,
    fun he hl hc ↦ tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc⟩

/-- `PaperLib.Matroid.tuttePolyLeft M t` is a `(Polynomial.X, Polynomial.C t)`-Tutte--Grothendieck
invariant. -/
theorem tuttePolyLeft_isTutteGrothendieckInvariant (t : R) :
    IsTutteGrothendieckInvariant (α := α) Polynomial.X (Polynomial.C t)
      (fun M _ ↦ PaperLib.Matroid.tuttePolyLeft M t) :=
  ⟨PaperLib.Matroid.emptyOn_tuttePolyLeft t, fun f ↦ PaperLib.Matroid.Iso.tuttePolyLeft_eq f t,
    fun he ↦ PaperLib.Matroid.IsLoop.tuttePolyLeft_eq he t,
    fun he ↦ PaperLib.Matroid.IsColoop.tuttePolyLeft_eq he t,
    fun he hl hc ↦
      PaperLib.Matroid.tuttePolyLeft_eq_add_of_not_isLoop_of_not_isColoop he hl hc t⟩

/-- Any `(Polynomial.X, Polynomial.C t)`-Tutte--Grothendieck invariant equals
`PaperLib.Matroid.tuttePolyLeft M t`. -/
theorem IsTutteGrothendieckInvariant.eq_tuttePolyLeft {t : R}
    {F : ∀ M : Matroid α, [M.Finite] → Polynomial R}
    (hF : IsTutteGrothendieckInvariant Polynomial.X (Polynomial.C t) F)
    (M : Matroid α) [M.Finite] : F M = PaperLib.Matroid.tuttePolyLeft M t :=
  (hF.eq_aeval_tuttePoly M).trans (PaperLib.Matroid.tuttePolyLeft_def M t).symm

/-- `PaperLib.Matroid.tuttePolyRight M t` is a `(Polynomial.C t, Polynomial.X)`-Tutte--Grothendieck
invariant. -/
theorem tuttePolyRight_isTutteGrothendieckInvariant (t : R) :
    IsTutteGrothendieckInvariant (α := α) (Polynomial.C t) Polynomial.X
      (fun M _ ↦ PaperLib.Matroid.tuttePolyRight M t) :=
  ⟨PaperLib.Matroid.emptyOn_tuttePolyRight t, fun f ↦ PaperLib.Matroid.Iso.tuttePolyRight_eq f t,
    fun he ↦ PaperLib.Matroid.IsLoop.tuttePolyRight_eq he t,
    fun he ↦ PaperLib.Matroid.IsColoop.tuttePolyRight_eq he t,
    fun he hl hc ↦
      PaperLib.Matroid.tuttePolyRight_eq_add_of_not_isLoop_of_not_isColoop he hl hc t⟩

/-- Any `(Polynomial.C t, Polynomial.X)`-Tutte--Grothendieck invariant equals
`PaperLib.Matroid.tuttePolyRight M t`. -/
theorem IsTutteGrothendieckInvariant.eq_tuttePolyRight {t : R}
    {F : ∀ M : Matroid α, [M.Finite] → Polynomial R}
    (hF : IsTutteGrothendieckInvariant (Polynomial.C t) Polynomial.X F)
    (M : Matroid α) [M.Finite] : F M = PaperLib.Matroid.tuttePolyRight M t :=
  (hF.eq_aeval_tuttePoly M).trans (PaperLib.Matroid.tuttePolyRight_def M t).symm

end TutteRecipe

/-! ### 2. Classic Enumerative Specializations -/

section EnumerativeSpecializations

variable {α : Type u} {β : Type u'} {R : Type v} [CommRing R] {M : Matroid α} {N : Matroid β}

/-- The number of bases of a matroid `M`. -/
noncomputable def baseCount (M : Matroid α) : ℕ := {B : Set α | M.IsBase B}.ncard

/-- Unfolded definition of `Matroid.baseCount`. -/
lemma baseCount_def (M : Matroid α) : M.baseCount = {B : Set α | M.IsBase B}.ncard := by
  rw [baseCount]

/-- The total number of independent sets of a matroid `M`. -/
noncomputable def totalIndepCount (M : Matroid α) : ℕ := {I : Set α | M.Indep I}.ncard

/-- Unfolded definition of `Matroid.totalIndepCount`. -/
lemma totalIndepCount_def (M : Matroid α) : M.totalIndepCount = {I : Set α | M.Indep I}.ncard := by
  rw [totalIndepCount]

/-- The number of spanning sets of a matroid `M`. -/
noncomputable def spanningCount (M : Matroid α) : ℕ := {S : Set α | M.Spanning S}.ncard

/-- Unfolded definition of `Matroid.spanningCount`. -/
lemma spanningCount_def (M : Matroid α) : M.spanningCount = {S : Set α | M.Spanning S}.ncard := by
  rw [spanningCount]

private lemma ncard_setOf_iso {P : Set α → Prop} {Q : Set β → Prop} (f : M.Iso N)
    (hP : ∀ A, P A → A ⊆ M.E) (hQ : ∀ B, Q B → B ⊆ N.E)
    (hPQ : ∀ A, A ⊆ M.E → (P A ↔ Q (f.image A))) : {A | P A}.ncard = {B | Q B}.ncard :=
  ncard_congr (fun A _ ↦ f.image A) (fun A hA ↦ (hPQ A (hP A hA)).mp hA)
    (fun A₁ A₂ hA₁ hA₂ hEq ↦ by
      have h := congr_arg f.symm.image hEq
      rwa [f.symm_image_image (hP A₁ hA₁), f.symm_image_image (hP A₂ hA₂)] at h)
    fun B hB ↦ ⟨f.symm.image B, (hPQ _ (f.symm.image_subset_ground B)).mpr
      ((f.image_symm_image (hQ B hB)).symm ▸ hB), f.image_symm_image (hQ B hB)⟩

/-- Isomorphic matroids have the same number of bases. -/
theorem Iso.baseCount_eq (f : M.Iso N) : M.baseCount = N.baseCount :=
  ncard_setOf_iso f (fun _ h ↦ h.subset_ground) (fun _ h ↦ h.subset_ground)
    fun _ hA ↦ (f.isBase_image_iff hA).symm

/-- Isomorphic matroids have the same number of independent sets. -/
theorem Iso.totalIndepCount_eq (f : M.Iso N) : M.totalIndepCount = N.totalIndepCount :=
  ncard_setOf_iso f (fun _ h ↦ h.subset_ground) (fun _ h ↦ h.subset_ground)
    fun _ hA ↦ (f.indep_image_iff hA).symm

/-- Isomorphic matroids have the same number of spanning sets. -/
theorem Iso.spanningCount_eq (f : M.Iso N) : M.spanningCount = N.spanningCount := by
  refine ncard_setOf_iso f (fun _ h ↦ h.subset_ground) (fun _ h ↦ h.subset_ground) fun S hS ↦ ?_
  rw [spanning_iff_exists_isBase_subset hS,
    spanning_iff_exists_isBase_subset (f.image_subset_ground S)]
  exact ⟨fun ⟨B, hB, hBS⟩ ↦
      ⟨f.image B, (f.isBase_image_iff hB.subset_ground).mpr hB, f.image_mono hBS⟩,
    fun ⟨B, hB, hBS⟩ ↦ ⟨f.symm.image B, (f.symm.isBase_image_iff hB.subset_ground).mpr hB,
      by simpa [f.symm_image_image hS] using f.symm.image_mono hBS⟩⟩

/-- The empty matroid has `1` base. -/
@[simp, grind =] theorem emptyOn_baseCount : (emptyOn α).baseCount = 1 := by
  rw [baseCount_def, show {B : Set α | (emptyOn α).IsBase B} = {∅} by
    ext B; simp [emptyOn_isBase_iff], ncard_singleton]

/-- The empty matroid has `1` independent set. -/
@[simp, grind =] theorem emptyOn_totalIndepCount : (emptyOn α).totalIndepCount = 1 := by
  rw [totalIndepCount_def, show {I : Set α | (emptyOn α).Indep I} = {∅} by ext I; simp,
    ncard_singleton]

/-- The empty matroid has `1` spanning set. -/
@[simp, grind =] theorem emptyOn_spanningCount : (emptyOn α).spanningCount = 1 := by
  rw [spanningCount_def, show {S : Set α | (emptyOn α).Spanning S} = {∅} by
    ext S; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun hS ↦ subset_empty_iff.mp (emptyOn_ground (α := α) ▸ hS.subset_ground),
      fun hS ↦ hS ▸ (emptyOn_ground (α := α) ▸ (emptyOn α).ground_spanning)⟩, ncard_singleton]

private lemma cast_aeval_pair_of_eval_eq (a b v : ℤ)
    (h : v = MvPolynomial.eval ![a, b] M.tuttePoly) :
    (v : R) = MvPolynomial.aeval ![(a : R), (b : R)] M.tuttePoly := by
  have h1 : (MvPolynomial.aeval (fun i : Fin 2 ↦ ((![a, b] i) : R))).toRingHom =
      (algebraMap ℤ R).comp (MvPolynomial.eval ![a, b]) :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun _ ↦ by simp
  have hv : (fun i : Fin 2 ↦ ((![a, b] : Fin 2 → ℤ) i : R)) = ![(a : R), (b : R)] := by
    ext i; fin_cases i <;> simp
  have h0 := RingHom.congr_fun h1 M.tuttePoly
  simp only [RingHom.comp_apply, eq_intCast] at h0; rw [hv, ← h] at h0; exact h0.symm

/-- `M.baseCount` equals `MvPolynomial.eval ![1, 1] M.tuttePoly`. -/
theorem baseCount_eq_eval_one_one_tuttePoly [M.Finite] :
    (M.baseCount : ℤ) = MvPolynomial.eval ![1, 1] M.tuttePoly := by
  rw [baseCount_def, eval_one_one_tuttePoly]

/-- Ring-polymorphic evaluation: `(M.baseCount : R) = MvPolynomial.aeval ![1, 1] M.tuttePoly`. -/
theorem baseCount_eq_aeval_one_one_tuttePoly [M.Finite] :
    (M.baseCount : R) = MvPolynomial.aeval ![1, 1] M.tuttePoly := by
  simpa using
    cast_aeval_pair_of_eval_eq (R := R) 1 1 M.baseCount baseCount_eq_eval_one_one_tuttePoly

/-- `M.totalIndepCount` equals `MvPolynomial.eval ![2, 1] M.tuttePoly`. -/
theorem totalIndepCount_eq_eval_two_one_tuttePoly [M.Finite] :
    (M.totalIndepCount : ℤ) = MvPolynomial.eval ![2, 1] M.tuttePoly := by
  rw [totalIndepCount_def, eval_two_one_tuttePoly]

/-- Ring-polymorphic evaluation:
`(M.totalIndepCount : R) = MvPolynomial.aeval ![2, 1] M.tuttePoly`. -/
theorem totalIndepCount_eq_aeval_two_one_tuttePoly [M.Finite] :
    (M.totalIndepCount : R) = MvPolynomial.aeval ![2, 1] M.tuttePoly := by
  simpa using cast_aeval_pair_of_eval_eq (R := R) 2 1 M.totalIndepCount
    totalIndepCount_eq_eval_two_one_tuttePoly

/-- `M.spanningCount` equals `MvPolynomial.eval ![1, 2] M.tuttePoly`. -/
theorem spanningCount_eq_eval_one_two_tuttePoly [M.Finite] :
    (M.spanningCount : ℤ) = MvPolynomial.eval ![1, 2] M.tuttePoly := by
  rw [spanningCount_def, eval_one_two_tuttePoly]

/-- Ring-polymorphic evaluation:
`(M.spanningCount : R) = MvPolynomial.aeval ![1, 2] M.tuttePoly`. -/
theorem spanningCount_eq_aeval_one_two_tuttePoly [M.Finite] :
    (M.spanningCount : R) = MvPolynomial.aeval ![1, 2] M.tuttePoly := by
  simpa using cast_aeval_pair_of_eval_eq (R := R) 1 2 M.spanningCount
    spanningCount_eq_eval_one_two_tuttePoly

/-- `(2 : ℤ) ^ M.E.ncard` equals `MvPolynomial.eval ![2, 2] M.tuttePoly`. -/
theorem ground_pow_eq_eval_two_two_tuttePoly [M.Finite] :
    (2 : ℤ) ^ M.E.ncard = MvPolynomial.eval ![2, 2] M.tuttePoly := eval_two_two_tuttePoly.symm

/-- Ring-polymorphic evaluation: `(2 : R) ^ M.E.ncard = MvPolynomial.aeval ![2, 2] M.tuttePoly`. -/
theorem ground_pow_eq_aeval_two_two_tuttePoly [M.Finite] :
    (2 : R) ^ M.E.ncard = MvPolynomial.aeval ![2, 2] M.tuttePoly := by
  simpa using cast_aeval_pair_of_eval_eq (R := R) 2 2 ((2 : ℕ) ^ M.E.ncard)
    (by simpa using ground_pow_eq_eval_two_two_tuttePoly (M := M))

private lemma dual_eval_tuttePoly (a b : ℤ) [M.Finite] :
    MvPolynomial.eval ![a, b] M✶.tuttePoly = MvPolynomial.eval ![b, a] M.tuttePoly := by
  rw [dual_tuttePoly, MvPolynomial.eval_rename]
  exact congr_arg (fun w ↦ MvPolynomial.eval w M.tuttePoly) (by ext i; fin_cases i <;> rfl)

/-- Whitney duality preserves the number of bases: `M✶.baseCount = M.baseCount`. -/
theorem dual_baseCount_eq [M.Finite] : M✶.baseCount = M.baseCount :=
  Nat.cast_injective (R := ℤ) <| by
    rw [baseCount_eq_eval_one_one_tuttePoly, baseCount_eq_eval_one_one_tuttePoly,
      dual_eval_tuttePoly]

/-- Whitney duality interchanges `M✶.totalIndepCount` and `M.spanningCount`. -/
theorem dual_totalIndepCount_eq_spanningCount [M.Finite] : M✶.totalIndepCount = M.spanningCount :=
  Nat.cast_injective (R := ℤ) <| by
    rw [totalIndepCount_eq_eval_two_one_tuttePoly, spanningCount_eq_eval_one_two_tuttePoly,
      dual_eval_tuttePoly]

/-- Whitney duality interchanges `M✶.spanningCount` and `M.totalIndepCount`. -/
theorem dual_spanningCount_eq_totalIndepCount [M.Finite] :
    M✶.spanningCount = M.totalIndepCount := by
  simpa using (M✶).dual_totalIndepCount_eq_spanningCount.symm

private lemma isTutteGrothendieckInvariant_of_eq_aeval {x y : R}
    (F : ∀ M : Matroid α, [M.Finite] → R)
    (hF : ∀ (M : Matroid α) [M.Finite], F M = MvPolynomial.aeval ![x, y] M.tuttePoly) :
    IsTutteGrothendieckInvariant x y F :=
  have h := aeval_tuttePoly_isTutteGrothendieckInvariant (α := α) x y
  ⟨(hF (emptyOn α)).trans h.emptyOn_eq, fun f ↦ (hF _).trans ((h.iso_eq f).trans (hF _).symm),
    fun he ↦ (hF _).trans ((h.isLoop_eq he).trans (by rw [← hF])),
    fun he ↦ (hF _).trans ((h.isColoop_eq he).trans (by rw [← hF])),
    fun he hl hc ↦ (hF _).trans ((h.delete_add_contract he hl hc).trans (by rw [← hF, ← hF]))⟩

/-- `M.baseCount` is a `(1, 1)`-Tutte--Grothendieck invariant. -/
theorem baseCount_isTutteGrothendieckInvariant :
    IsTutteGrothendieckInvariant (α := α) (1 : R) 1 (fun M _ ↦ (M.baseCount : R)) :=
  isTutteGrothendieckInvariant_of_eq_aeval _ fun _ _ ↦ baseCount_eq_aeval_one_one_tuttePoly

/-- `M.totalIndepCount` is a `(2, 1)`-Tutte--Grothendieck invariant. -/
theorem totalIndepCount_isTutteGrothendieckInvariant :
    IsTutteGrothendieckInvariant (α := α) (2 : R) 1 (fun M _ ↦ (M.totalIndepCount : R)) :=
  isTutteGrothendieckInvariant_of_eq_aeval _ fun _ _ ↦ totalIndepCount_eq_aeval_two_one_tuttePoly

/-- `M.spanningCount` is a `(1, 2)`-Tutte--Grothendieck invariant. -/
theorem spanningCount_isTutteGrothendieckInvariant :
    IsTutteGrothendieckInvariant (α := α) (1 : R) 2 (fun M _ ↦ (M.spanningCount : R)) :=
  isTutteGrothendieckInvariant_of_eq_aeval _ fun _ _ ↦ spanningCount_eq_aeval_one_two_tuttePoly

/-- `2 ^ M.E.ncard` is a `(2, 2)`-Tutte--Grothendieck invariant. -/
theorem ground_pow_isTutteGrothendieckInvariant :
    IsTutteGrothendieckInvariant (α := α) (2 : R) 2 (fun M _ ↦ (2 : R) ^ M.E.ncard) :=
  isTutteGrothendieckInvariant_of_eq_aeval _ fun _ _ ↦ ground_pow_eq_aeval_two_two_tuttePoly

end EnumerativeSpecializations

/-! ### 3. Parallel-Element Characteristic Invariance -/

section ParallelCharPoly

variable {α : Type u} {M : Matroid α} {e₁ e₂ : α} {T : Set α}

/-- **Parallel-element invariance of `Matroid.charPoly`**: if `e₁ ≠ e₂` and `{e₁, e₂}` is a
two-element circuit of a finite matroid `M`, then `M.charPoly = (M ＼ {e₁}).charPoly`. -/
theorem charPoly_eq_deleteElem_of_isCircuit_pair [M.Finite] (hne : e₁ ≠ e₂)
    (hC : M.IsCircuit {e₁, e₂}) : M.charPoly = (M ＼ {e₁}).charPoly := by
  have he₁ : e₁ ∈ M.E := hC.subset_ground (mem_insert e₁ {e₂})
  have he₂ : e₂ ∈ M.E := hC.subset_ground (mem_insert_of_mem e₁ (mem_singleton e₂))
  have hl₁ : ¬ M.IsLoop e₁ := (indep_singleton.mp (hC.ssubset_indep (ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr (mem_insert e₁ {e₂}), fun heq ↦ hne.symm
      (mem_singleton_iff.mp (heq ▸ mem_insert_of_mem e₁ (mem_singleton e₂)))⟩))).not_isLoop
  have hloop₂ : (M ／ {e₁}).IsLoop e₂ := by
    rw [← singleton_dep, dep_iff, contract_ground,
      (isNonloop_of_not_isLoop he₁ hl₁).contractElem_indep_iff]
    exact ⟨fun h ↦ hC.not_indep (by simpa [insert_comm] using h.2),
      singleton_subset_iff.mpr ⟨he₂, hne.symm⟩⟩
  rw [charPoly_eq_sub_of_not_isLoop_of_not_isColoop he₁ hl₁
    (fun hc ↦ hc.notMem_isCircuit hC (mem_insert e₁ {e₂})), hloop₂.charPoly_eq_zero, sub_zero]

/-- Repeated parallel reduction for `Matroid.charPoly`: if `T ⊆ M.E` and every element
`e ∈ M.E \ T` forms a 2-element circuit `{e, t}` with some `t ∈ T`, then
`M.charPoly = (M ↾ T).charPoly`. -/
theorem charPoly_restrict_eq_of_forall_isCircuit_pair [M.Finite] (hT : T ⊆ M.E)
    (hcov : ∀ e ∈ M.E \ T, ∃ t ∈ T, M.IsCircuit {e, t}) : M.charPoly = (M ↾ T).charPoly := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite], T ⊆ M.E → (M.E \ T).ncard ≤ n →
      (∀ e ∈ M.E \ T, ∃ t ∈ T, M.IsCircuit {e, t}) → M.charPoly = (M ↾ T).charPoly from
    this (M.E \ T).ncard M hT le_rfl hcov
  intro n; induction n with
  | zero => intro M _ hT h0 _; rw [Subset.antisymm hT (sdiff_eq_empty.mp
      ((ncard_eq_zero M.ground_finite.sdiff).mp (by omega))), restrict_ground_eq_self]
  | succ n ih =>
    intro M _ hT hle hcov; rcases (M.E \ T).eq_empty_or_nonempty with hemp | ⟨e, he⟩
    · rw [Subset.antisymm hT (sdiff_eq_empty.mp hemp), restrict_ground_eq_self]
    · obtain ⟨t, htT, hC⟩ := hcov e he; have het : e ≠ t := fun h ↦ he.2 (h ▸ htT)
      have hTdel : T ⊆ (M ＼ {e}).E := by
        rw [delete_ground]; exact subset_sdiff.mpr ⟨hT, disjoint_singleton_right.mpr he.2⟩
      have hcard : ((M ＼ {e}).E \ T).ncard ≤ n := by
        rw [delete_ground, sdiff_sdiff_comm]
        have := ncard_sdiff_singleton_add_one he M.ground_finite.sdiff; omega
      have hcov_del : ∀ e' ∈ (M ＼ {e}).E \ T, ∃ t' ∈ T, (M ＼ {e}).IsCircuit {e', t'} := by
        intro e' he'; rw [delete_ground] at he'; obtain ⟨t', ht'T, hC'⟩ := hcov e' ⟨he'.1.1, he'.2⟩
        refine ⟨t', ht'T, delete_isCircuit_iff.mpr ⟨hC', disjoint_singleton_right.mpr ?_⟩⟩
        rintro (rfl | rfl); exacts [he'.1.2 rfl, he.2 ht'T]
      have hres : (M ＼ {e}) ↾ T = M ↾ T := by rw [delete_eq_restrict,
        restrict_restrict_eq _ (subset_sdiff.mpr ⟨hT, disjoint_singleton_right.mpr he.2⟩)]
      rw [charPoly_eq_deleteElem_of_isCircuit_pair het hC, ih (M ＼ {e}) hTdel hcard hcov_del, hres]

end ParallelCharPoly

/-! ### 4. Non-Degenerate and Boundary Witnesses -/

section Witnesses

/-- Concrete enumerative witness on `U_{2,4}` (`unif 2 4`). -/
private theorem unif_two_four_enumerative_witness :
    (unif 2 4).baseCount = 6 ∧ (unif 2 4).totalIndepCount = 11 ∧
      (unif 2 4).spanningCount = 11 ∧ 2 ^ (unif 2 4).E.ncard = 16 :=
  ⟨Nat.cast_injective (R := ℤ) (by simpa [baseCount_eq_aeval_one_one_tuttePoly] using
      unif_two_four_aeval_tuttePoly (1 : ℤ) 1),
   Nat.cast_injective (R := ℤ) (by simpa [totalIndepCount_eq_aeval_two_one_tuttePoly] using
      unif_two_four_aeval_tuttePoly (2 : ℤ) 1),
   Nat.cast_injective (R := ℤ) (by simpa [spanningCount_eq_aeval_one_two_tuttePoly] using
      unif_two_four_aeval_tuttePoly (1 : ℤ) 2),
   by simp [unif_ground]⟩

/-- Closed-form Tutte polynomial of `U_{3,4}` (`unif 3 4`): `x^3 + x^2 + x + y`. -/
theorem unif_three_four_tuttePoly : (unif 3 4).tuttePoly =
    MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [unif_tuttePoly_eq (by omega) (by omega), show Finset.Icc 1 3 = {1, 2, 3} by decide,
    show 4 - 3 = 1 by omega, Finset.Icc_self,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), Finset.sum_singleton]; norm_num; ring

/-- Closed-form Tutte polynomial of `U_{1,4}` (`unif 1 4`): `y^3 + y^2 + y + x`. -/
theorem unif_one_four_tuttePoly : (unif 1 4).tuttePoly =
    MvPolynomial.X 1 ^ 3 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 + MvPolynomial.X 0 := by
  rw [unif_tuttePoly_eq (by omega) (by omega), show Finset.Icc 1 3 = {1, 2, 3} by decide,
    show 4 - 1 = 3 by omega, Finset.Icc_self,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), Finset.sum_singleton]; norm_num; ring

/-- Concrete enumerative witness on `U_{3,4}` (`unif 3 4`). -/
private theorem unif_three_four_enumerative_witness :
    (unif 3 4).baseCount = 4 ∧ (unif 3 4).totalIndepCount = 15 ∧
      (unif 3 4).spanningCount = 5 ∧ 2 ^ (unif 3 4).E.ncard = 16 :=
  ⟨Nat.cast_injective (R := ℤ) (by
     rw [baseCount_eq_eval_one_one_tuttePoly, unif_three_four_tuttePoly]; norm_num),
   Nat.cast_injective (R := ℤ) (by
     rw [totalIndepCount_eq_eval_two_one_tuttePoly, unif_three_four_tuttePoly]; norm_num),
   Nat.cast_injective (R := ℤ) (by
     rw [spanningCount_eq_eval_one_two_tuttePoly, unif_three_four_tuttePoly]; norm_num),
   by simp [unif_ground]⟩

/-- Whitney duality witness comparing `U_{3,4}` and `U_{1,4}`. -/
private theorem unif_three_four_dual_witness :
    (unif 1 4).tuttePoly = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (unif 3 4).tuttePoly ∧
      (unif 1 4).totalIndepCount = (unif 3 4).spanningCount ∧ (unif 1 4).totalIndepCount = 5 := by
  have hd : (unif 3 4)✶ = unif 1 4 := unif_dual_eq (k := 3) (n := 4) (by omega)
  have h2 : (unif 1 4).totalIndepCount = (unif 3 4).spanningCount := by
    rw [← hd, dual_totalIndepCount_eq_spanningCount]
  exact ⟨by rw [← hd, dual_tuttePoly], h2, h2.trans unif_three_four_enumerative_witness.2.2.1⟩

/-- Loop vs. coloop separation witness (`U_{0,1}` vs. `U_{1,1}`). -/
private theorem unif_zero_one_vs_one_one_witness :
    (unif 0 1).tuttePoly = MvPolynomial.X 1 ∧ (unif 1 1).tuttePoly = MvPolynomial.X 0 ∧
      (unif 0 1).charPoly = 0 ∧ (unif 1 1).charPoly = Polynomial.X - 1 ∧
      (unif 0 1).totalIndepCount = 1 ∧ (unif 1 1).totalIndepCount = 2 ∧
      (unif 0 1).spanningCount = 2 ∧ (unif 1 1).spanningCount = 1 := by
  have ht0 : (unif 0 1).tuttePoly = MvPolynomial.X 1 := by simp [unif_zero_tuttePoly]
  have ht1 : (unif 1 1).tuttePoly = MvPolynomial.X 0 := by simp [unif_self_tuttePoly]
  refine ⟨ht0, ht1, (unif_isLoop_iff (r := 0) (n := 1) (e := 0)).mpr rfl |>.charPoly_eq_zero, by
    rw [charPoly_eq_aeval_tuttePoly, show (unif 1 1).rank = 1 by simp, ht1]; simp,
    Nat.cast_injective (R := ℤ) (by rw [totalIndepCount_eq_eval_two_one_tuttePoly, ht0]; simp),
    Nat.cast_injective (R := ℤ) (by rw [totalIndepCount_eq_eval_two_one_tuttePoly, ht1]; simp),
    Nat.cast_injective (R := ℤ) (by rw [spanningCount_eq_eval_one_two_tuttePoly, ht0]; simp),
    Nat.cast_injective (R := ℤ) (by rw [spanningCount_eq_eval_one_two_tuttePoly, ht1]; simp)⟩

end Witnesses

end Matroid
