module

public import PaperLib.Combinatorics.Matroid.Connectivity
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Tutte Polynomial, Broken Circuits, and Crapo's Beta Invariant

Develops Tutte's corank-nullity polynomial `Matroid.tuttePoly`, the characteristic polynomial
`Matroid.charPoly`, broken circuits and Whitney's NBC theorem (`Matroid.IsBrokenCircuit`,
`Matroid.IsNBC`, `Matroid.charPoly_eq_finsum_isNBC`), and Crapo's beta invariant
`Matroid.crapoBeta` on finite matroids.

## Main declarations
- `Matroid.tuttePoly`, `Matroid.charPoly`, `Matroid.disjointSum_tuttePoly`,
  `Matroid.IsSeparator.tuttePoly_eq_mul`, `Matroid.dual_tuttePoly`,
  `Matroid.charPoly_eq_aeval_tuttePoly`: Tutte and characteristic polynomials and evaluations.
- `Matroid.IsBrokenCircuit`, `Matroid.IsNBC`, `Matroid.IsNBC.indep`,
  `Matroid.charPoly_eq_finsum_isNBC`: broken circuits, NBC complex, and Whitney's NBC theorem.
- `Matroid.crapoBeta`, `Matroid.coeff_X_zero_tuttePoly_eq_crapoBeta`, `Matroid.crapoBeta_nonneg`,
  `Matroid.dual_crapoBeta_eq`, `Matroid.IsSeparator.crapoBeta_eq_zero`,
  `Matroid.connected_of_crapoBeta_pos`, `Matroid.unif_crapoBeta`: Crapo's beta invariant.

## References

* Himadri Shekhar Chakraborty, Tsuyoshi Miezaki, Chong Zheng, *Weighted Tutte-Grothendieck
  polynomials of graphs*, arXiv:2203.14366 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function

namespace Matroid

/-! ### 1. Tutte Polynomial and Characteristic Polynomial -/

section TutteAndCharPoly

variable {α β : Type*} {M N : Matroid α} {e : α}

/-- The bivariate Tutte polynomial $T_M(x, y) \in \mathbb{Z}[x, y]$ of a matroid `M`. -/
noncomputable def tuttePoly (M : Matroid α) : MvPolynomial (Fin 2) ℤ :=
  ∑ᶠ A : {A : Set α // A ⊆ M.E},
    (MvPolynomial.X 0 - 1) ^ M.corank (A : Set α) * (MvPolynomial.X 1 - 1) ^ M.nullity (A : Set α)

/-- Unfolded definition of `Matroid.tuttePoly`. -/
lemma tuttePoly_def (M : Matroid α) :
    M.tuttePoly = ∑ᶠ A : {A : Set α // A ⊆ M.E},
      (MvPolynomial.X 0 - 1) ^ M.corank (A : Set α) *
        (MvPolynomial.X 1 - 1) ^ M.nullity (A : Set α) := rfl

/-- The univariate characteristic polynomial $\chi_M(t) \in \mathbb{Z}[t]$ of a matroid `M`. -/
noncomputable def charPoly (M : Matroid α) : Polynomial ℤ :=
  ∑ᶠ A : {A : Set α // A ⊆ M.E},
    (-1 : Polynomial ℤ) ^ (A : Set α).ncard * Polynomial.X ^ M.corank (A : Set α)

/-- Unfolded definition of `Matroid.charPoly`. -/
lemma charPoly_def (M : Matroid α) :
    M.charPoly = ∑ᶠ A : {A : Set α // A ⊆ M.E},
      (-1 : Polynomial ℤ) ^ (A : Set α).ncard * Polynomial.X ^ M.corank (A : Set α) := rfl

private lemma map_finsum_mem_of_finite {γ R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (g : F) {s : Set γ} (hs : s.Finite) (f : γ → R) :
    g (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, g (f x) :=
  (AddMonoidHom.ofClass g).map_finsum_mem f hs

private lemma induction_ncard_ground (P : ∀ M : Matroid α, [M.Finite] → Prop)
    (hbase : ∀ M : Matroid α, [M.Finite] → M.E = ∅ → P M)
    (hstep : ∀ M : Matroid α, [M.Finite] → M.E.Nonempty →
      (∀ N : Matroid α, [N.Finite] → N.E.ncard < M.E.ncard → P N) → P M)
    (M : Matroid α) [M.Finite] : P M := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n → P M from this M.E.ncard M le_rfl
  intro n; induction n with
  | zero => intro M _ h0; exact hbase M ((ncard_eq_zero M.ground_finite).mp (by omega))
  | succ n ih =>
    intro M _ hle; rcases eq_or_lt_of_le hle with _ | hlt
    · exact hstep M (nonempty_of_ncard_ne_zero (by omega)) fun N _ _ ↦ ih N (by omega)
    · exact ih M (Nat.lt_succ_iff.mp hlt)

private lemma deleteElem_ncard_lt [M.Finite] (he : e ∈ M.E) : (M ＼ {e}).E.ncard < M.E.ncard := by
  have h := ncard_sdiff_singleton_add_one he M.ground_finite; rw [delete_ground]; omega

private lemma contractElem_ncard_lt [M.Finite] (he : e ∈ M.E) : (M ／ {e}).E.ncard < M.E.ncard := by
  have h := ncard_sdiff_singleton_add_one he M.ground_finite; rw [contract_ground]; omega

private lemma tuttePoly_eq_finsum_powerset (M : Matroid α) :
    M.tuttePoly = ∑ᶠ A ∈ 𝒫 M.E,
      (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A :=
  M.tuttePoly_def.trans <| finsum_subtype_eq_finsum_cond
    (f := fun A ↦ (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A)
    (· ⊆ M.E)

private lemma charPoly_eq_finsum_powerset (M : Matroid α) :
    M.charPoly = ∑ᶠ A ∈ 𝒫 M.E, (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ M.corank A :=
  M.charPoly_def.trans <| finsum_subtype_eq_finsum_cond
    (f := fun A ↦ (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ M.corank A) (· ⊆ M.E)

private lemma iso_bijOn_powerset {N : Matroid β} (f : M.Iso N) : BijOn f.image (𝒫 M.E) (𝒫 N.E) :=
  ⟨fun _ _ ↦ f.image_subset_ground _,
    fun _ hA _ hB h ↦ by rw [← f.symm_image_image hA, h, f.symm_image_image hB],
    fun B hB ↦ ⟨f.symm.image B, f.symm.image_subset_ground B, f.image_symm_image hB⟩⟩

/-- Isomorphic matroids have identical Tutte polynomials. -/
theorem Iso.tuttePoly_eq {N : Matroid β} (f : M.Iso N) : M.tuttePoly = N.tuttePoly := by
  rw [tuttePoly_eq_finsum_powerset, tuttePoly_eq_finsum_powerset]
  exact finsum_mem_eq_of_bijOn f.image (iso_bijOn_powerset f) fun A hA ↦ by
    rw [f.corank_image hA, f.nullity_image hA]

/-- Isomorphic matroids have identical characteristic polynomials. -/
theorem Iso.charPoly_eq {N : Matroid β} (f : M.Iso N) : M.charPoly = N.charPoly := by
  rw [charPoly_eq_finsum_powerset, charPoly_eq_finsum_powerset]
  exact finsum_mem_eq_of_bijOn f.image (iso_bijOn_powerset f) fun A hA ↦ by
    rw [f.ncard_image hA, f.corank_image hA]

/-- The Tutte polynomial of the empty matroid is `1`. -/
@[simp] theorem emptyOn_tuttePoly : (emptyOn α).tuttePoly = 1 := by
  rw [tuttePoly_eq_finsum_powerset, emptyOn_ground, powerset_empty, finsum_mem_singleton,
    ← emptyOn_ground (α := α), corank_ground, emptyOn_ground, nullity_empty, pow_zero, pow_zero,
    mul_one]

/-- The characteristic polynomial of the empty matroid is `1`. -/
@[simp] theorem emptyOn_charPoly : (emptyOn α).charPoly = 1 := by
  rw [charPoly_eq_finsum_powerset, emptyOn_ground, powerset_empty, finsum_mem_singleton,
    ncard_empty, ← emptyOn_ground (α := α), corank_ground, pow_zero, pow_zero, mul_one]

private lemma rk_insert_loop_eq (he : M.IsLoop e) (A : Set α) [RankFinite M] :
    M.rk (insert e A) = M.rk A :=
  (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set A) he.mem_ground).mp (he.mem_closure A)

private lemma rk_insert_coloop_eq (he : M.IsColoop e) {A : Set α} (heA : e ∉ A) [RankFinite M] :
    M.rk (insert e A) = M.rk A + 1 := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' A
  have hbasis : M.IsBasis' (insert e I) (insert e A) := by
    rw [isBasis'_iff_isBasis_inter_ground, insert_inter_of_mem he.mem_ground]
    exact hI.isBasis_inter_ground.insert_isBasis_insert (he.insert_indep_of_indep hI.indep)
  rw [hbasis.rk_eq_ncard, hI.rk_eq_ncard,
    ncard_insert_of_notMem (fun h ↦ heA (hI.subset h)) hI.indep.finite]

private lemma corank_deleteElem_of_not_isColoop (hc : ¬ M.IsColoop e)
    {A : Set α} (hA : A ⊆ M.E \ {e}) : (M ＼ {e}).corank A = M.corank A := by
  rw [corank_def, corank_def, deleteElem_rank_eq_of_not_isColoop hc, delete_rk_eq,
    sdiff_singleton_eq_self (fun h ↦ (hA h).2 rfl)]

private lemma nullity_deleteElem {A : Set α} (hA : A ⊆ M.E \ {e}) :
    (M ＼ {e}).nullity A = M.nullity A := by
  rw [nullity_def, nullity_def, delete_ground, inter_eq_self_of_subset_left hA,
    inter_eq_self_of_subset_left (hA.trans sdiff_subset), delete_rk_eq,
    sdiff_singleton_eq_self (fun h ↦ (hA h).2 rfl)]

private lemma corank_insert_eq_contractElem_corank [RankFinite M] (hl : M.IsNonloop e)
    (A : Set α) : (M ／ {e}).corank A = M.corank (insert e A) := by
  have h1 := M.contract_rk_add_rk_eq {e} A
  rw [union_singleton, hl.indep.rk_eq_ncard, ncard_singleton] at h1
  have h2 := hl.contractElem_rank_add_one_eq
  have h3 := (M ／ {e}).rk_add_corank A; have h4 := M.rk_add_corank (insert e A); omega

private lemma rk_add_nullity_of_subset [M.Finite] {A : Set α} (hA : A ⊆ M.E) :
    M.rk A + M.nullity A = A.ncard := by
  have hsub : A ∩ M.E = A := inter_eq_self_of_subset_left hA
  simpa [hsub] using M.rk_add_nullity (X := A) (hsub.symm ▸ M.set_finite A hA)

private lemma nullity_insert_eq_contractElem_nullity [M.Finite] (hl : M.IsNonloop e)
    {A : Set α} (hA : A ⊆ M.E \ {e}) : (M ／ {e}).nullity A = M.nullity (insert e A) := by
  have h1 := M.contract_rk_add_rk_eq {e} A
  rw [union_singleton, hl.indep.rk_eq_ncard, ncard_singleton] at h1
  have h2 := (M ／ {e}).rk_add_nullity_of_subset hA
  have h3 := M.rk_add_nullity_of_subset (insert_subset hl.mem_ground (hA.trans sdiff_subset))
  rw [ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl) (M.set_finite A (hA.trans sdiff_subset))] at h3
  omega

/-- Loop recurrence for the Tutte polynomial: `T_M(x, y) = y T_{M \setminus \{e\}}(x, y)`. -/
theorem IsLoop.tuttePoly_eq [M.Finite] (he : M.IsLoop e) :
    M.tuttePoly = MvPolynomial.X 1 * (M ＼ {e}).tuttePoly := by
  rw [tuttePoly_eq_finsum_powerset, tuttePoly_eq_finsum_powerset, delete_ground,
    finsum_mem_powerset_sdiff_elem M.ground_finite he.mem_ground,
    ← finsum_mem_add_distrib M.ground_finite.sdiff.powerset, mul_finsum_mem]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  have hrk : M.rk (insert e A) = M.rk A := rk_insert_loop_eq he A
  have hc_ins : M.corank (insert e A) = M.corank A := by rw [corank_def, corank_def, hrk]
  have hn_ins : M.nullity (insert e A) = M.nullity A + 1 := by
    have h1 := M.rk_add_nullity_of_subset (hA.trans sdiff_subset)
    have h2 := M.rk_add_nullity_of_subset (insert_subset he.mem_ground (hA.trans sdiff_subset))
    rw [ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl) (M.set_finite A (hA.trans sdiff_subset)),
      hrk] at h2
    omega
  rw [hc_ins, hn_ins, corank_deleteElem_of_not_isColoop he.not_isColoop hA,
    nullity_deleteElem hA, pow_succ]; ring

/-- Coloop recurrence for the Tutte polynomial: `T_M(x, y) = x T_{M / \{e\}}(x, y)`. -/
theorem IsColoop.tuttePoly_eq [M.Finite] (he : M.IsColoop e) :
    M.tuttePoly = MvPolynomial.X 0 * (M ／ {e}).tuttePoly := by
  rw [tuttePoly_eq_finsum_powerset, tuttePoly_eq_finsum_powerset, contract_ground,
    finsum_mem_powerset_sdiff_elem M.ground_finite he.mem_ground,
    ← finsum_mem_add_distrib M.ground_finite.sdiff.powerset, mul_finsum_mem]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  have hrk : M.rk (insert e A) = M.rk A + 1 := rk_insert_coloop_eq he (fun h ↦ (hA h).2 rfl)
  have hc_base : M.corank A = (M ／ {e}).corank A + 1 := by
    have h1 := corank_insert_eq_contractElem_corank he.isNonloop A
    have h2 := M.rk_add_corank A; have h3 := M.rk_add_corank (insert e A); omega
  have hn_base : M.nullity A = (M ／ {e}).nullity A := by
    have h1 := nullity_insert_eq_contractElem_nullity he.isNonloop hA
    have h2 := M.rk_add_nullity_of_subset (hA.trans sdiff_subset)
    have h3 := M.rk_add_nullity_of_subset (insert_subset he.mem_ground (hA.trans sdiff_subset))
    rw [ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl) (M.set_finite A (hA.trans sdiff_subset)),
      hrk] at h3
    omega
  rw [hc_base, hn_base, ← corank_insert_eq_contractElem_corank he.isNonloop A,
    ← nullity_insert_eq_contractElem_nullity he.isNonloop hA, pow_succ]; ring

/-- Coloop deletion form for the Tutte polynomial: `T_M(x, y) = x T_{M \setminus \{e\}}(x, y)`. -/
theorem IsColoop.tuttePoly_eq_deleteElem [M.Finite] (he : M.IsColoop e) :
    M.tuttePoly = MvPolynomial.X 0 * (M ＼ {e}).tuttePoly := by
  rw [he.tuttePoly_eq, contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr he)]

/-- Deletion-contraction recurrence for the Tutte polynomial at an ordinary element `e ∈ M.E`. -/
theorem tuttePoly_eq_add_of_not_isLoop_of_not_isColoop [M.Finite] (he : e ∈ M.E)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) :
    M.tuttePoly = (M ＼ {e}).tuttePoly + (M ／ {e}).tuttePoly := by
  have hnl : M.IsNonloop e := isNonloop_of_not_isLoop he hl
  rw [tuttePoly_eq_finsum_powerset, tuttePoly_eq_finsum_powerset, tuttePoly_eq_finsum_powerset,
    delete_ground, contract_ground, finsum_mem_powerset_sdiff_elem M.ground_finite he]
  exact congr_arg₂ (· + ·)
    (finsum_mem_congr rfl fun _ hA ↦ by
      rw [corank_deleteElem_of_not_isColoop hc hA, nullity_deleteElem hA])
    (finsum_mem_congr rfl fun A hA ↦ by
      rw [corank_insert_eq_contractElem_corank hnl A,
        nullity_insert_eq_contractElem_nullity hnl hA])

private instance disjointSum_finite [M.Finite] [N.Finite] (h : Disjoint M.E N.E) :
    (M.disjointSum N h).Finite :=
  ⟨M.disjointSum_ground_eq (N := N) (h := h) ▸ M.ground_finite.union N.ground_finite⟩

/-- Direct-sum multiplicativity of the Tutte polynomial: `T_{M \oplus N} = T_M T_N`. -/
@[simp] theorem disjointSum_tuttePoly [M.Finite] [N.Finite] (h : Disjoint M.E N.E) :
    (M.disjointSum N h).tuttePoly = M.tuttePoly * N.tuttePoly := by
  rw [tuttePoly_eq_finsum_powerset, tuttePoly_eq_finsum_powerset, tuttePoly_eq_finsum_powerset,
    disjointSum_ground_eq]
  let φ : Set α × Set α → Set α := fun p ↦ p.1 ∪ p.2
  have hbij : BijOn φ (𝒫 M.E ×ˢ 𝒫 N.E) (𝒫 (M.E ∪ N.E)) := by
    refine ⟨fun ⟨A, B⟩ ⟨hA, hB⟩ ↦ union_subset_union hA hB, ?_, fun C hC ↦
      ⟨(C ∩ M.E, C ∩ N.E), ⟨inter_subset_right, inter_subset_right⟩,
        (inter_union_distrib_left C M.E N.E).symm.trans (inter_eq_self_of_subset_left hC)⟩⟩
    rintro ⟨A₁, B₁⟩ ⟨hA₁, hB₁⟩ ⟨A₂, B₂⟩ ⟨hA₂, hB₂⟩ (heq : A₁ ∪ B₁ = A₂ ∪ B₂)
    exact Prod.ext
      (by simpa [union_inter_distrib_right, inter_eq_self_of_subset_left hA₁,
        inter_eq_self_of_subset_left hA₂, (h.symm.mono_left hB₁).inter_eq,
        (h.symm.mono_left hB₂).inter_eq] using congr_arg (· ∩ M.E) heq)
      (by simpa [union_inter_distrib_right, inter_eq_self_of_subset_left hB₁,
        inter_eq_self_of_subset_left hB₂, (h.mono_left hA₁).inter_eq,
        (h.mono_left hA₂).inter_eq] using congr_arg (· ∩ N.E) heq)
  have hterm : ∀ p ∈ 𝒫 M.E ×ˢ 𝒫 N.E,
      ((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ M.corank p.1 *
        (MvPolynomial.X 1 - 1) ^ M.nullity p.1) *
      ((MvPolynomial.X 0 - 1) ^ N.corank p.2 * (MvPolynomial.X 1 - 1) ^ N.nullity p.2) =
      (MvPolynomial.X 0 - 1) ^ (M.disjointSum N h).corank (φ p) *
        (MvPolynomial.X 1 - 1) ^ (M.disjointSum N h).nullity (φ p) := by
    rintro ⟨A, B⟩ ⟨hA : A ⊆ M.E, hB : B ⊆ N.E⟩
    have hrk : (M.disjointSum N h).rk (A ∪ B) = M.rk A + N.rk B := by
      rw [disjointSum_rk h (M.isRkFinite_set _) (N.isRkFinite_set _),
        ← M.rk_inter_ground (A ∪ B), ← N.rk_inter_ground (A ∪ B), union_inter_distrib_right,
        inter_eq_self_of_subset_left hA, (h.symm.mono_left hB).inter_eq, union_empty,
        union_inter_distrib_right, (h.mono_left hA).inter_eq, inter_eq_self_of_subset_left hB,
        empty_union]
    have hcorank : (M.disjointSum N h).corank (A ∪ B) = M.corank A + N.corank B := by
      have h1 := (M.disjointSum N h).rk_add_corank (A ∪ B); have h2 := M.rk_add_corank A
      have h3 := N.rk_add_corank B; have h4 := disjointSum_rank M N h; omega
    have hnull : (M.disjointSum N h).nullity (A ∪ B) = M.nullity A + N.nullity B := by
      have h1 := (M.disjointSum N h).rk_add_nullity_of_subset
        (M.disjointSum_ground_eq (N := N) (h := h) ▸ union_subset_union hA hB)
      rw [ncard_union_eq (h.mono hA hB) (M.set_finite A hA) (N.set_finite B hB)] at h1
      have h2 := M.rk_add_nullity_of_subset hA; have h3 := N.rk_add_nullity_of_subset hB; omega
    change _ = (MvPolynomial.X 0 - 1) ^ (M.disjointSum N h).corank (A ∪ B) *
      (MvPolynomial.X 1 - 1) ^ (M.disjointSum N h).nullity (A ∪ B)
    rw [hcorank, hnull, pow_add, pow_add]; ring
  rw [← finsum_mem_eq_of_bijOn φ hbij hterm]
  have hprod : M.ground_finite.powerset.toFinset ×ˢ N.ground_finite.powerset.toFinset =
      (M.ground_finite.powerset.prod N.ground_finite.powerset).toFinset := by ext p; simp
  rw [finsum_mem_eq_finite_toFinset_sum _ (M.ground_finite.powerset.prod N.ground_finite.powerset),
    ← hprod, Finset.sum_product]
  change ∑ x ∈ M.ground_finite.powerset.toFinset, ∑ y ∈ N.ground_finite.powerset.toFinset,
      ((MvPolynomial.X 0 - 1) ^ M.corank x * (MvPolynomial.X 1 - 1) ^ M.nullity x) *
      ((MvPolynomial.X 0 - 1) ^ N.corank y * (MvPolynomial.X 1 - 1) ^ N.nullity y) = _
  rw [← Finset.sum_mul_sum, ← finsum_mem_eq_finite_toFinset_sum _ M.ground_finite.powerset,
    ← finsum_mem_eq_finite_toFinset_sum _ N.ground_finite.powerset]

/-- If `S` is a separator of a finite matroid `M`, its Tutte polynomial factors across `S` and
`M.E \ S`. -/
theorem IsSeparator.tuttePoly_eq_mul [M.Finite] {S : Set α} (hS : M.IsSeparator S) :
    M.tuttePoly = (M ↾ S).tuttePoly * (M ↾ (M.E \ S)).tuttePoly := by
  have : (M ↾ S).Finite := ⟨M.ground_finite.subset hS.subset_ground⟩
  have : (M ↾ (M.E \ S)).Finite := ⟨M.ground_finite.subset sdiff_subset⟩
  exact (congr_arg tuttePoly hS.eq_disjointSum).trans (disjointSum_tuttePoly disjoint_sdiff_right)

/-- Whitney duality for the Tutte polynomial: `T_{M^*}(x, y) = T_M(y, x)`. -/
theorem dual_tuttePoly [M.Finite] :
    M✶.tuttePoly = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) M.tuttePoly := by
  rw [tuttePoly_eq_finsum_powerset, tuttePoly_eq_finsum_powerset, dual_ground,
    map_finsum_mem_of_finite (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))
      M.ground_finite.powerset]
  refine finsum_mem_eq_of_bijOn (fun A ↦ M.E \ A)
    ⟨fun _ _ ↦ sdiff_subset, fun A hA B hB (h : M.E \ A = M.E \ B) ↦ by
      rw [← sdiff_sdiff_cancel_left hA, h, sdiff_sdiff_cancel_left hB],
      fun B hB ↦ ⟨M.E \ B, sdiff_subset, sdiff_sdiff_cancel_left hB⟩⟩ fun A hA ↦ ?_
  rw [M.dual_corank_eq_nullity_compl hA, M.dual_nullity_eq_corank_compl hA]
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right, mul_comm]

/-! #### Combinatorial Evaluations and Characteristic Polynomial Specialization -/
private lemma finsum_mem_one_eq_ncard {γ : Type*} {s : Set γ} (hs : s.Finite) :
    (∑ᶠ _ ∈ s, (1 : ℤ)) = s.ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, nsmul_eq_mul, mul_one,
    ncard_eq_toFinset_card s hs]

private lemma finsum_mem_ite_one_eq_ncard {s : Set α} (hs : s.Finite)
    (P : Set α → Prop) [DecidablePred P] (hP : ∀ A, P A → A ⊆ s) :
    (∑ᶠ A ∈ 𝒫 s, (if P A then (1 : ℤ) else 0)) = ({A | P A}.ncard : ℤ) := by
  have h1 : ∑ᶠ A ∈ {A | P A}, (if P A then (1 : ℤ) else 0) = ({A | P A}.ncard : ℤ) :=
    (finsum_mem_congr rfl fun _ hA ↦ ite_eq_left hA).trans
      (finsum_mem_one_eq_ncard (hs.powerset.subset fun A hA ↦ hP A hA))
  have h2 : ∑ᶠ A ∈ 𝒫 s \ {A | P A}, (if P A then (1 : ℤ) else 0) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun _ hA ↦ ite_eq_right hA.2
  rw [← finsum_mem_add_sdiff (fun A hA ↦ hP A hA) hs.powerset, h1, h2, add_zero]

private lemma finsum_powerset_neg_one_pow_ncard {s : Set α} (hs : s.Finite) (hne : s.Nonempty) :
    ∑ᶠ A ∈ 𝒫 s, (-1 : ℤ) ^ A.ncard = 0 := by
  obtain ⟨x, hx⟩ := hne
  have h1 : ∀ A ∈ 𝒫 (s \ {x}),
      (-1 : ℤ) ^ (insert x A).ncard = (-1 : ℤ) * (-1 : ℤ) ^ A.ncard := fun A hA ↦ by
    rw [ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl) (hs.sdiff.subset hA), pow_succ']
  rw [finsum_mem_powerset_sdiff_elem hs hx, finsum_mem_congr rfl h1, ← mul_finsum_mem, neg_one_mul,
    add_neg_cancel]

private lemma eval_tuttePoly_eq [M.Finite] (v : Fin 2 → ℤ) :
    MvPolynomial.eval v M.tuttePoly =
      ∑ᶠ A ∈ 𝒫 M.E, (v 0 - 1) ^ M.corank A * (v 1 - 1) ^ M.nullity A := by
  rw [tuttePoly_eq_finsum_powerset,
    map_finsum_mem_of_finite (MvPolynomial.eval v) M.ground_finite.powerset]
  exact finsum_mem_congr rfl fun _ _ ↦ by simp

/-- Evaluating the Tutte polynomial of a finite matroid `M` at `(1, 1)` counts its bases. -/
theorem eval_one_one_tuttePoly [M.Finite] :
    MvPolynomial.eval ![1, 1] M.tuttePoly = ({B | M.IsBase B}.ncard : ℤ) := by
  classical
  rw [eval_tuttePoly_eq, ← finsum_mem_ite_one_eq_ncard M.ground_finite M.IsBase
    (fun _ hB ↦ hB.subset_ground)]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
    zero_pow_eq]
  have hiff : (M.corank A = 0 ∧ M.nullity A = 0) ↔ M.IsBase A := by
    rw [M.corank_eq_zero_iff_spanning hA, M.nullity_eq_zero_iff_indep hA (M.set_finite A hA)]
    exact ⟨fun ⟨hs, hi⟩ ↦ hi.isBase_of_spanning hs, fun hB ↦ ⟨hB.spanning, hB.indep⟩⟩
  by_cases hB : M.IsBase A
  · obtain ⟨hc, hn⟩ := hiff.mpr hB; simp [hc, hn, hB]
  · by_cases hc : M.corank A = 0 <;> simp_all

/-- Evaluating `M.tuttePoly` at `(2, 1)` counts independent sets of `M`. -/
theorem eval_two_one_tuttePoly [M.Finite] :
    MvPolynomial.eval ![2, 1] M.tuttePoly = ({I | M.Indep I}.ncard : ℤ) := by
  classical
  rw [eval_tuttePoly_eq, ← finsum_mem_ite_one_eq_ncard M.ground_finite M.Indep
    (fun _ hI ↦ hI.subset_ground)]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  have h21 : (2 : ℤ) - 1 = 1 := by norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h21, one_pow,
    one_mul, sub_self, zero_pow_eq, M.nullity_eq_zero_iff_indep hA (M.set_finite A hA)]

/-- Evaluating `M.tuttePoly` at `(1, 2)` counts spanning sets of `M`. -/
theorem eval_one_two_tuttePoly [M.Finite] :
    MvPolynomial.eval ![1, 2] M.tuttePoly = ({S | M.Spanning S}.ncard : ℤ) := by
  classical
  rw [eval_tuttePoly_eq, ← finsum_mem_ite_one_eq_ncard M.ground_finite M.Spanning
    (fun _ hS ↦ hS.subset_ground)]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  have h21 : (2 : ℤ) - 1 = 1 := by norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, h21,
    one_pow, mul_one, zero_pow_eq, M.corank_eq_zero_iff_spanning hA]

/-- Evaluating the Tutte polynomial of a finite matroid `M` at `(2, 2)` yields `2 ^ M.E.ncard`. -/
theorem eval_two_two_tuttePoly [M.Finite] :
    MvPolynomial.eval ![2, 2] M.tuttePoly = 2 ^ M.E.ncard := by
  have h21 : (2 : ℤ) - 1 = 1 := by norm_num
  rw [eval_tuttePoly_eq, finsum_mem_congr rfl (g := fun _ ↦ (1 : ℤ)) (fun _ _ ↦ by simp [h21]),
    finsum_mem_one_eq_ncard M.ground_finite.powerset, ncard_powerset M.E M.ground_finite,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Evaluating the Tutte polynomial of a nonempty finite matroid at `(0, 0)` yields `0`. -/
theorem eval_zero_zero_tuttePoly_of_nonempty [M.Finite] [M.Nonempty] :
    MvPolynomial.eval ![0, 0] M.tuttePoly = 0 := by
  rw [eval_tuttePoly_eq]
  have hterm : ∀ A ∈ 𝒫 M.E,
      ((![0, 0] : Fin 2 → ℤ) 0 - 1) ^ M.corank A * ((![0, 0] : Fin 2 → ℤ) 1 - 1) ^ M.nullity A =
        (-1 : ℤ) ^ M.rank * (-1 : ℤ) ^ A.ncard := fun A hA ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub]
    have h1 := M.rk_add_corank A; have h2 := M.rk_add_nullity_of_subset hA
    calc (-1 : ℤ) ^ M.corank A * (-1 : ℤ) ^ M.nullity A
        = (-1 : ℤ) ^ (M.corank A + M.nullity A + 2 * M.rk A) := by
            rw [pow_add, pow_mul, ← pow_add]; simp
      _ = (-1 : ℤ) ^ M.rank * (-1 : ℤ) ^ A.ncard := by
          rw [show M.corank A + M.nullity A + 2 * M.rk A = M.rank + A.ncard by omega, pow_add]
  rw [finsum_mem_congr rfl hterm, ← mul_finsum_mem,
    finsum_powerset_neg_one_pow_ncard M.ground_finite M.ground_nonempty, mul_zero]

/-- Characteristic polynomial specialization: `χ_M(t) = (-1)^{r(M)} T_M(1 - t, 0)`. -/
theorem charPoly_eq_aeval_tuttePoly [M.Finite] :
    M.charPoly =
      (-1 : Polynomial ℤ) ^ M.rank * MvPolynomial.aeval ![1 - Polynomial.X, 0] M.tuttePoly := by
  rw [charPoly_eq_finsum_powerset, tuttePoly_eq_finsum_powerset,
    map_finsum_mem_of_finite (MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)])
      M.ground_finite.powerset, mul_finsum_mem]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_sub_cancel_left, zero_sub]
  have hnegX : (-Polynomial.X : Polynomial ℤ) ^ M.corank A =
      (-1 : Polynomial ℤ) ^ M.corank A * Polynomial.X ^ M.corank A := by
    rw [show (-Polynomial.X : Polynomial ℤ) = (-1) * Polynomial.X by ring, mul_pow]
  have h1 := M.rk_add_corank A; have h2 := M.rk_add_nullity_of_subset hA
  have hsign : (-1 : Polynomial ℤ) ^ M.rank * (-1) ^ M.corank A * (-1) ^ M.nullity A =
      (-1 : Polynomial ℤ) ^ A.ncard := by
    rw [← pow_add, ← pow_add,
      show M.rank + M.corank A + M.nullity A = A.ncard + 2 * M.corank A by omega, pow_add, pow_mul]
    simp
  rw [← hsign, hnegX]; ring

/-- If a finite matroid `M` contains a loop, its characteristic polynomial vanishes. -/
theorem IsLoop.charPoly_eq_zero [M.Finite] (he : M.IsLoop e) : M.charPoly = 0 := by
  rw [charPoly_eq_aeval_tuttePoly, he.tuttePoly_eq, map_mul, MvPolynomial.aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, mul_zero]

/-- Coloop recurrence for the characteristic polynomial: `χ_M(t) = (t - 1) χ_{M / \{e\}}(t)`. -/
theorem IsColoop.charPoly_eq [M.Finite] (he : M.IsColoop e) :
    M.charPoly = (Polynomial.X - 1) * (M ／ {e}).charPoly := by
  rw [charPoly_eq_aeval_tuttePoly, (M ／ {e}).charPoly_eq_aeval_tuttePoly, he.tuttePoly_eq,
    ← he.isNonloop.contractElem_rank_add_one_eq, pow_succ, map_mul, MvPolynomial.aeval_X,
    Matrix.cons_val_zero]; ring

/-- Deletion-contraction recurrence for `charPoly` at an ordinary element `e ∈ M.E`. -/
theorem charPoly_eq_sub_of_not_isLoop_of_not_isColoop [M.Finite] (he : e ∈ M.E)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) :
    M.charPoly = (M ＼ {e}).charPoly - (M ／ {e}).charPoly := by
  have hnl : M.IsNonloop e := isNonloop_of_not_isLoop he hl
  rw [charPoly_eq_aeval_tuttePoly, (M ＼ {e}).charPoly_eq_aeval_tuttePoly,
    (M ／ {e}).charPoly_eq_aeval_tuttePoly, tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc,
    deleteElem_rank_eq_of_not_isColoop hc, ← hnl.contractElem_rank_add_one_eq, pow_succ, map_add]
  ring

end TutteAndCharPoly

/-! ### 2. Broken Circuits and Whitney's NBC Theorem -/

section BrokenCircuits

variable {α : Type*} [LinearOrder α] {M : Matroid α} {B C I J : Set α} {e : α}

/-- A subset `B` is a broken circuit of `M` if `B = C \ {e}` for a circuit `C` with minimum `e`. -/
def IsBrokenCircuit (M : Matroid α) (B : Set α) : Prop :=
  ∃ C e, M.IsCircuit C ∧ IsLeast C e ∧ B = C \ {e}

/-- Unfolded definition of `Matroid.IsBrokenCircuit`. -/
lemma isBrokenCircuit_def (M : Matroid α) (B : Set α) :
    M.IsBrokenCircuit B ↔ ∃ C e, M.IsCircuit C ∧ IsLeast C e ∧ B = C \ {e} := Iff.rfl

/-- Every broken circuit of `M` is contained in `M.E`. -/
lemma IsBrokenCircuit.subset_ground (hB : M.IsBrokenCircuit B) : B ⊆ M.E := by
  obtain ⟨C, _, hC, -, rfl⟩ := hB; exact sdiff_subset.trans hC.subset_ground

/-- A subset `I ⊆ M.E` is no-broken-circuit (`IsNBC`) in `M` if it contains no broken circuit. -/
def IsNBC (M : Matroid α) (I : Set α) : Prop :=
  I ⊆ M.E ∧ ∀ ⦃B : Set α⦄, M.IsBrokenCircuit B → ¬ B ⊆ I

/-- Unfolded definition of `Matroid.IsNBC`. -/
lemma isNBC_def (M : Matroid α) (I : Set α) :
    M.IsNBC I ↔ I ⊆ M.E ∧ ∀ ⦃B : Set α⦄, M.IsBrokenCircuit B → ¬ B ⊆ I := Iff.rfl

/-- Every no-broken-circuit subset of `M` lies in the ground set `M.E`. -/
lemma IsNBC.subset_ground (hI : M.IsNBC I) : I ⊆ M.E := hI.1

/-- Downward hereditary closure of `IsNBC`. -/
lemma IsNBC.subset (hJ : M.IsNBC J) (hIJ : I ⊆ J) : M.IsNBC I :=
  ⟨hIJ.trans hJ.1, fun _ hB hBI ↦ hJ.2 hB (hBI.trans hIJ)⟩

private lemma exists_isLeast_of_finite {s : Set α} (hs : s.Finite) (hne : s.Nonempty) :
    ∃ x, IsLeast s x :=
  ⟨hs.toFinset.min' (hs.toFinset_nonempty.mpr hne), by
    simpa [hs.coe_toFinset] using Finset.isLeast_min' hs.toFinset (hs.toFinset_nonempty.mpr hne)⟩

private lemma exists_isGreatest_of_finite {s : Set α} (hs : s.Finite) (hne : s.Nonempty) :
    ∃ x, IsGreatest s x :=
  ⟨hs.toFinset.max' (hs.toFinset_nonempty.mpr hne), by
    simpa [hs.coe_toFinset] using Finset.isGreatest_max' hs.toFinset (hs.toFinset_nonempty.mpr hne)⟩

/-- The empty set is NBC in `M` if and only if `M` is loopless. -/
@[simp] lemma isNBC_empty_iff_loopless : M.IsNBC ∅ ↔ M.Loopless := by
  rw [isNBC_def, and_iff_right (empty_subset M.E), loopless_iff_forall_not_isLoop]
  refine ⟨fun h x _ hx ↦ h ⟨{x}, x, hx.isCircuit, ⟨mem_singleton x, fun _ hy ↦ hy.ge⟩, by simp⟩
    (empty_subset _), ?_⟩
  rintro h _ ⟨C, m, hC, hm, rfl⟩ hsub
  have hCeq := Subset.antisymm (sdiff_eq_empty.mp (subset_empty_iff.mp hsub))
    (singleton_subset_iff.mpr hm.1)
  exact h m (hC.subset_ground hm.1) (singleton_isCircuit.mp (hCeq ▸ hC))

private lemma IsLoop.not_isNBC (he : M.IsLoop e) (I : Set α) : ¬ M.IsNBC I := fun hI ↦
  hI.2 ⟨{e}, e, he.isCircuit, ⟨mem_singleton e, fun _ hy ↦ hy.ge⟩, by simp⟩ (empty_subset I)

/-- Every no-broken-circuit subset of a finitary matroid `M` is independent in `M`. -/
theorem IsNBC.indep [Finitary M] (hI : M.IsNBC I) : M.Indep I := by
  rw [indep_iff_not_dep, and_iff_left hI.subset_ground]; intro hdep
  obtain ⟨C, hCI, hC⟩ := hdep.exists_isCircuit_subset
  obtain ⟨m, hm⟩ := exists_isLeast_of_finite hC.finite hC.nonempty
  exact hI.2 ⟨C, m, hC, hm, rfl⟩ (sdiff_subset.trans hCI)

/-- Greatest-element deletion equivalence for NBC subsets of a loopless matroid. -/
theorem isNBC_deleteElem_iff_of_isGreatest [M.Loopless]
    (he : IsGreatest M.E e) (hI : I ⊆ M.E \ {e}) : M.IsNBC I ↔ (M ＼ {e}).IsNBC I := by
  rw [isNBC_def, isNBC_def, delete_ground, and_iff_right (hI.trans sdiff_subset), and_iff_right hI]
  constructor
  · rintro h _ ⟨C, m, hC, hm, rfl⟩ hsub; exact h ⟨C, m, hC.of_delete, hm, rfl⟩ hsub
  · rintro h _ ⟨C, m, hC, hm, rfl⟩ hsub
    by_cases heC : e ∈ C
    · obtain ⟨x, hxC, hxe⟩ := (loopless_iff_forall_isCircuit.mp ‹M.Loopless› C hC).exists_ne e
      exact (hI (hsub ⟨heC, fun h_eq ↦
        (hm.2 hxC).not_gt (h_eq ▸ lt_of_le_of_ne (he.2 (hC.subset_ground hxC)) hxe)⟩)).2 rfl
    · exact h ⟨C, m, delete_isCircuit_iff.mpr ⟨hC, disjoint_singleton_right.mpr heC⟩, hm, rfl⟩ hsub

/-- Greatest-element contraction equivalence for NBC subsets of a loopless finite matroid. -/
theorem isNBC_insert_iff_contractElem_isNBC_of_isGreatest [M.Finite] [M.Loopless]
    (he : IsGreatest M.E e) (hJ : J ⊆ M.E \ {e}) : M.IsNBC (insert e J) ↔ (M ／ {e}).IsNBC J := by
  rw [isNBC_def, isNBC_def, contract_ground,
    and_iff_right (insert_subset he.1 (hJ.trans sdiff_subset)), and_iff_right hJ]
  constructor
  · rintro h _ ⟨D, m, hD, hmD, rfl⟩ hsub
    obtain ⟨C, hC, hDC, hCDu⟩ := hD.exists_subset_isCircuit_of_contract
    have heD : e ∉ D := fun h_in ↦ (hD.subset_ground h_in).2 rfl
    have hDeq : D = C \ {e} := Subset.antisymm (subset_sdiff_singleton hDC heD)
      (sdiff_subset_iff.mpr (union_comm D {e} ▸ hCDu))
    by_cases heC : e ∈ C
    · have hm_lt_e : m < e := lt_of_le_of_ne (he.2 (hC.subset_ground (hDC hmD.1)))
        (fun h_eq ↦ heD (h_eq ▸ hmD.1))
      have hmC : IsLeast C m := ⟨hDC hmD.1, fun x hxC ↦ by
        rcases eq_or_ne x e with hxe | hxe
        · exact hxe ▸ hm_lt_e.le
        · exact hmD.2 (hDeq.symm ▸ ⟨hxC, hxe⟩)⟩
      refine h ⟨C, m, hC, hmC, rfl⟩ fun x ⟨hxC, hxm⟩ ↦ ?_
      rcases eq_or_ne x e with hxe | hxe
      · exact hxe ▸ mem_insert e J
      · exact mem_insert_of_mem e (hsub ⟨hDeq.symm ▸ ⟨hxC, hxe⟩, hxm⟩)
    · obtain rfl : C = D := by rw [hDeq, sdiff_singleton_eq_self heC]
      exact h ⟨C, m, hC, hmD, rfl⟩ (hsub.trans (subset_insert e J))
  · rintro h _ ⟨C, m, hC, hmC, rfl⟩ hsub
    obtain ⟨y, hyC, hye⟩ := (loopless_iff_forall_isCircuit.mp ‹M.Loopless› C hC).exists_ne e
    have hme : m ≠ e := ((hmC.2 hyC).trans_lt (lt_of_le_of_ne (he.2 (hC.subset_ground hyC)) hye)).ne
    have hCe_sub : (C \ {e}) \ {m} ⊆ J := fun x ⟨⟨hxC, hxe⟩, hxm⟩ ↦
      (hsub ⟨hxC, hxm⟩).resolve_left hxe
    obtain ⟨D, hDCe, hD⟩ := (hC.contract_dep_of_not_subset (C := {e})
      fun hsub_e ↦ hme (hsub_e hmC.1)).exists_isCircuit_subset
    obtain ⟨d, hd⟩ := exists_isLeast_of_finite hD.finite hD.nonempty
    refine h ⟨D, d, hD, hd, rfl⟩ ?_
    rcases eq_or_ne m d with rfl | hmd
    · exact (sdiff_subset_sdiff_left hDCe).trans hCe_sub
    · exact sdiff_subset.trans fun x hxD ↦
        hCe_sub ⟨hDCe hxD, fun hxm ↦ hmd (le_antisymm (hmC.2 (hDCe hd.1).1) (hxm ▸ hd.2 hxD))⟩

private lemma finsum_isNBC_eq_finsum_mem (N : Matroid α) :
    (∑ᶠ I : {I : Set α // N.IsNBC I},
      (-1 : Polynomial ℤ) ^ (I : Set α).ncard * Polynomial.X ^ (N.rank - (I : Set α).ncard)) =
    ∑ᶠ I ∈ {I | N.IsNBC I}, (-1 : Polynomial ℤ) ^ I.ncard * Polynomial.X ^ (N.rank - I.ncard) :=
  finsum_subtype_eq_finsum_cond
    (f := fun I ↦ (-1 : Polynomial ℤ) ^ I.ncard * Polynomial.X ^ (N.rank - I.ncard)) N.IsNBC

/-- **Whitney's Broken-Circuit Theorem**: the characteristic polynomial of any finite matroid `M`
equals the alternating generating sum over its no-broken-circuit subsets. -/
theorem charPoly_eq_finsum_isNBC [M.Finite] :
    M.charPoly = ∑ᶠ I : {I : Set α // M.IsNBC I},
      (-1 : Polynomial ℤ) ^ (I : Set α).ncard * Polynomial.X ^ (M.rank - (I : Set α).ncard) := by
  refine induction_ncard_ground
    (fun M _ ↦ M.charPoly = ∑ᶠ I : {I : Set α // M.IsNBC I},
      (-1 : Polynomial ℤ) ^ (I : Set α).ncard * Polynomial.X ^ (M.rank - (I : Set α).ncard))
    (fun M _ hE ↦ ?_) (fun M _ hne ih ↦ ?_) M
  · rw [ground_eq_empty_iff.mp hE, emptyOn_charPoly, finsum_isNBC_eq_finsum_mem]
    have hset : {I : Set α | (emptyOn α).IsNBC I} = {∅} := Set.ext fun I ↦
      ⟨fun h ↦ subset_empty_iff.mp h.subset_ground, fun h ↦ h.symm ▸ isNBC_empty_iff_loopless.mpr
        (loopless_iff_forall_not_isLoop.mpr fun _ hx ↦ (notMem_empty _ hx).elim)⟩
    rw [hset, finsum_mem_singleton, ncard_empty, Nat.sub_zero, pow_zero, ← rk_ground,
      emptyOn_ground, rk_empty, pow_zero, mul_one]
  · by_cases hloop : ∃ x, M.IsLoop x
    · obtain ⟨x, hx⟩ := hloop
      have : IsEmpty {I : Set α // M.IsNBC I} := ⟨fun ⟨I, hI⟩ ↦ hx.not_isNBC I hI⟩
      rw [hx.charPoly_eq_zero, finsum_of_isEmpty]
    · push Not at hloop
      have : M.Loopless := loopless_iff_forall_not_isLoop.mpr fun x _ ↦ hloop x
      obtain ⟨e, he⟩ := exists_isGreatest_of_finite M.ground_finite hne
      have hnl : M.IsNonloop e := isNonloop_of_not_isLoop he.1 (hloop e)
      have ih_del := ih (M ＼ {e}) (deleteElem_ncard_lt he.1)
      have ih_con := ih (M ／ {e}) (contractElem_ncard_lt he.1)
      rw [finsum_isNBC_eq_finsum_mem] at ih_del ih_con ⊢
      have hpart : {I : Set α | M.IsNBC I} =
          {J | (M ＼ {e}).IsNBC J} ∪ (insert e '' {J | (M ／ {e}).IsNBC J}) := by
        ext I; simp only [Set.mem_ofPred_eq, mem_union, mem_image]
        by_cases heI : e ∈ I
        · have hins : insert e (I \ {e}) = I := by
            rw [insert_sdiff_singleton, insert_eq_of_mem heI]
          refine ⟨fun hI ↦ Or.inr ⟨I \ {e}, ?_, hins⟩, ?_⟩
          · rwa [← isNBC_insert_iff_contractElem_isNBC_of_isGreatest he
              (sdiff_subset_sdiff_left hI.subset_ground), hins]
          · rintro (hdel | ⟨J, hJ, rfl⟩)
            · exact ((hdel.subset_ground heI).2 rfl).elim
            · exact (isNBC_insert_iff_contractElem_isNBC_of_isGreatest he hJ.subset_ground).mpr hJ
        · refine ⟨fun hI ↦ Or.inl ((isNBC_deleteElem_iff_of_isGreatest he
            (subset_sdiff_singleton hI.subset_ground heI)).mp hI), ?_⟩
          rintro (hdel | ⟨J, -, rfl⟩)
          · exact (isNBC_deleteElem_iff_of_isGreatest he hdel.subset_ground).mpr hdel
          · exact (heI (mem_insert e J)).elim
      have hdisj : Disjoint {J | (M ＼ {e}).IsNBC J} (insert e '' {J | (M ／ {e}).IsNBC J}) :=
        disjoint_iff_forall_ne.mpr fun A hA _ ⟨J, _, hJ⟩ hEq ↦
          (hA.subset_ground (hEq ▸ hJ ▸ mem_insert e J)).2 rfl
      have hinj : InjOn (insert e) {J : Set α | (M ／ {e}).IsNBC J} := fun J₁ hJ₁ J₂ hJ₂ h_eq ↦ by
        simpa [insert_sdiff_self_of_notMem (fun h ↦ (hJ₁.subset_ground h).2 rfl),
          insert_sdiff_self_of_notMem (fun h ↦ (hJ₂.subset_ground h).2 rfl)] using
          congr_arg (· \ {e}) h_eq
      have hfin_con : {J : Set α | (M ／ {e}).IsNBC J}.Finite :=
        (M ／ {e}).ground_finite.powerset.subset fun _ hJ ↦ hJ.subset_ground
      rw [hpart, finsum_mem_union hdisj
          ((M ＼ {e}).ground_finite.powerset.subset fun _ hJ ↦ hJ.subset_ground)
          (hfin_con.image (insert e)), finsum_mem_image hinj]
      have hcon_term : ∀ J ∈ {J : Set α | (M ／ {e}).IsNBC J},
          (-1 : Polynomial ℤ) ^ (insert e J).ncard * Polynomial.X ^ (M.rank - (insert e J).ncard) =
          (-1 : Polynomial ℤ) * ((-1 : Polynomial ℤ) ^ J.ncard *
            Polynomial.X ^ ((M ／ {e}).rank - J.ncard)) := fun J hJ ↦ by
        rw [ncard_insert_of_notMem (fun h ↦ (hJ.subset_ground h).2 rfl)
            ((M ／ {e}).set_finite J hJ.subset_ground),
          ← hnl.contractElem_rank_add_one_eq, Nat.add_sub_add_right, pow_succ']; ring
      rw [finsum_mem_congr rfl hcon_term, ← mul_finsum_mem, ← ih_con, neg_one_mul]
      by_cases hc : M.IsColoop e
      · have hdel_term : ∀ J ∈ {J : Set α | (M ＼ {e}).IsNBC J},
            (-1 : Polynomial ℤ) ^ J.ncard * Polynomial.X ^ (M.rank - J.ncard) =
            Polynomial.X * ((-1 : Polynomial ℤ) ^ J.ncard *
              Polynomial.X ^ ((M ＼ {e}).rank - J.ncard)) := fun J hJ ↦ by
          have hJle : J.ncard ≤ (M ＼ {e}).rank := hJ.indep.rk_eq_ncard ▸ (M ＼ {e}).rk_le_rank J
          have hrk := hc.deleteElem_rank_add_one_eq
          rw [show M.rank - J.ncard = ((M ＼ {e}).rank - J.ncard) + 1 by omega, pow_succ]; ring
        rw [hc.charPoly_eq, finsum_mem_congr rfl hdel_term, ← mul_finsum_mem, ← ih_del,
          (contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr hc)).symm]; ring
      · rw [charPoly_eq_sub_of_not_isLoop_of_not_isColoop he.1 (hloop e) hc,
          (finsum_mem_congr rfl fun _ _ ↦ by
            rw [← deleteElem_rank_eq_of_not_isColoop hc]).trans ih_del.symm, sub_eq_add_neg]

end BrokenCircuits

section BrokenCircuitWitnesses

/-- Positive non-vacuity witness for `Matroid.IsBrokenCircuit`. -/
theorem exists_isBrokenCircuit (α : Type*) [LinearOrder α] [Nontrivial α] :
    ∃ (M : Matroid α) (B : Set α), M.IsBrokenCircuit B ∧ B.Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm (lt_of_le_of_ne (le_of_not_gt hlt) hxy.symm)
  refine ⟨unifOn {x, y} 1, {y}, ⟨{x, y}, x, unifOn_isCircuit_iff.mpr ⟨Subset.rfl,
    by rw [encard_pair hxy]; norm_num⟩, ⟨mem_insert x {y}, ?_⟩, (pair_sdiff_left hxy).symm⟩,
    singleton_nonempty y⟩
  rintro z (rfl | rfl) <;> [exact le_rfl; exact hlt.le]

/-- Negative non-tautology witness for `Matroid.IsBrokenCircuit`. -/
theorem exists_not_isBrokenCircuit (α : Type*) [LinearOrder α] [Nontrivial α] :
    ∃ (M : Matroid α) (B : Set α), B ⊆ M.E ∧ ¬ M.IsBrokenCircuit B := by
  obtain ⟨x, _, _⟩ := exists_pair_ne α
  refine ⟨freeOn {x}, {x}, Subset.rfl, fun ⟨C, m, hC, hm, heq⟩ ↦ ?_⟩
  obtain rfl : m = x := hC.subset_ground hm.1
  exact (heq ▸ mem_singleton m : m ∈ C \ {m}).2 rfl

/-- Positive non-vacuity witness for `Matroid.IsNBC`. -/
theorem exists_isNBC (α : Type*) [LinearOrder α] [Nontrivial α] :
    ∃ (M : Matroid α) (I : Set α), M.IsNBC I ∧ I.Nonempty := by
  obtain ⟨x, y, _⟩ := exists_pair_ne α
  exact ⟨freeOn {x, y}, {x, y}, ⟨Subset.rfl, fun _ ⟨_, _, hC, _, _⟩ _ ↦
    hC.not_indep (freeOn_indep hC.subset_ground)⟩, insert_nonempty x {y}⟩

/-- Negative non-tautology witness for `Matroid.IsNBC`. -/
theorem exists_not_isNBC (α : Type*) [LinearOrder α] [Nontrivial α] :
    ∃ (M : Matroid α) (I : Set α), I ⊆ M.E ∧ ¬ M.IsNBC I := by
  obtain ⟨x, _, _⟩ := exists_pair_ne α
  exact ⟨loopyOn {x}, {x}, Subset.rfl, fun hI ↦ hI.2 ⟨{x}, x,
    (loopyOn_isLoop_iff.mpr (mem_singleton x)).isCircuit, ⟨mem_singleton x, fun _ hy ↦ hy.ge⟩,
    by simp⟩ (empty_subset _)⟩

end BrokenCircuitWitnesses

/-! ### 3. Crapo's Beta Invariant -/

section CrapoBeta

variable {α β : Type*} {M N : Matroid α} {e : α}

/-- Crapo's beta invariant $\beta(M) \in \mathbb{Z}$ of a matroid `M`. -/
noncomputable def crapoBeta (M : Matroid α) : ℤ :=
  (-1 : ℤ) ^ M.rank *
    ∑ᶠ A : {A : Set α // A ⊆ M.E}, (-1 : ℤ) ^ (A : Set α).ncard * (M.rk (A : Set α) : ℤ)

/-- Unfolded definition of `Matroid.crapoBeta`. -/
lemma crapoBeta_def (M : Matroid α) :
    M.crapoBeta = (-1 : ℤ) ^ M.rank *
      ∑ᶠ A : {A : Set α // A ⊆ M.E}, (-1 : ℤ) ^ (A : Set α).ncard * (M.rk (A : Set α) : ℤ) := rfl

private lemma crapoBeta_eq_finsum_powerset (M : Matroid α) :
    M.crapoBeta = (-1 : ℤ) ^ M.rank * ∑ᶠ A ∈ 𝒫 M.E, (-1 : ℤ) ^ A.ncard * (M.rk A : ℤ) :=
  congr_arg ((-1 : ℤ) ^ M.rank * ·) <| finsum_subtype_eq_finsum_cond
    (f := fun A ↦ (-1 : ℤ) ^ A.ncard * (M.rk A : ℤ)) (· ⊆ M.E)

/-- Isomorphic matroids have equal Crapo beta invariants. -/
theorem Iso.crapoBeta_eq {N : Matroid β} (f : M.Iso N) : M.crapoBeta = N.crapoBeta := by
  rw [crapoBeta_eq_finsum_powerset, crapoBeta_eq_finsum_powerset, f.rank_eq]
  exact congr_arg _ <| finsum_mem_eq_of_bijOn f.image (iso_bijOn_powerset f) fun A hA ↦ by
    rw [f.ncard_image hA, f.rk_image hA]

/-- Crapo's beta invariant of the empty matroid is `0`. -/
@[simp] theorem emptyOn_crapoBeta : (emptyOn α).crapoBeta = 0 := by
  rw [crapoBeta_eq_finsum_powerset, emptyOn_ground, powerset_empty, finsum_mem_singleton, rk_empty,
    Nat.cast_zero, mul_zero, mul_zero]

private lemma single_element_isLoop_or_isColoop (hE : M.E = {e}) :
    M.IsLoop e ∨ M.IsColoop e := by
  by_cases hl : M.IsLoop e
  · exact Or.inl hl
  · refine Or.inr (isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ ?_)
    obtain ⟨B₀, hB₀, heB₀⟩ := (isNonloop_of_not_isLoop (hE ▸ mem_singleton e) hl).exists_mem_isBase
    have hB₀eq : B₀ = {e} := Subset.antisymm (hB₀.subset_ground.trans hE.subset)
      (singleton_subset_iff.mpr heB₀)
    have hBeq : B = {e} := eq_of_subset_of_ncard_le (hB.subset_ground.trans hE.subset)
      (by rw [ncard_singleton, hB.ncard_eq_rank, ← hB₀.ncard_eq_rank, hB₀eq, ncard_singleton])
      (finite_singleton e)
    exact hBeq ▸ mem_singleton e

private lemma sdiff_singleton_nonempty_of_not_isLoop_of_not_isColoop
    (he : e ∈ M.E) (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) : (M.E \ {e}).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h_empty
  exact (single_element_isLoop_or_isColoop
    (Subset.antisymm h_empty (singleton_subset_iff.mpr he))).elim hl hc

private lemma ground_eq_singleton_of_mem_of_not_two_le_ncard [M.Finite]
    (he : e ∈ M.E) (h2 : ¬ 2 ≤ M.E.ncard) : M.E = {e} :=
  (eq_of_subset_of_ncard_le (singleton_subset_iff.mpr he) (by rw [ncard_singleton]; omega)
    M.ground_finite).symm

private lemma finsum_powerset_alt_rk_sdiff [M.Finite] (he : e ∈ M.E) :
    ∑ᶠ A ∈ 𝒫 M.E, (-1 : ℤ) ^ A.ncard * (M.rk A : ℤ) =
      ∑ᶠ A ∈ 𝒫 (M.E \ {e}), (-1 : ℤ) ^ A.ncard * ((M.rk A : ℤ) - (M.rk (insert e A) : ℤ)) := by
  rw [finsum_mem_powerset_sdiff_elem M.ground_finite he,
    ← finsum_mem_add_distrib M.ground_finite.sdiff.powerset]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  rw [ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl) (M.set_finite A (hA.trans sdiff_subset)),
    pow_succ]; ring

/-- If a finite matroid `M` has a loop, its Crapo beta invariant is `0`. -/
theorem IsLoop.crapoBeta_eq_zero [M.Finite] (he : M.IsLoop e) : M.crapoBeta = 0 := by
  rw [crapoBeta_eq_finsum_powerset, finsum_powerset_alt_rk_sdiff he.mem_ground,
    finsum_mem_eq_zero_of_forall_eq_zero fun A _ ↦ by
      rw [rk_insert_loop_eq he A, sub_self, mul_zero], mul_zero]

/-- On a single-element coloop matroid `M.E = {e}`, Crapo's beta invariant equals `1`. -/
theorem crapoBeta_eq_one_of_ground_eq_singleton [M.Finite] (hE : M.E = {e}) (he : M.IsColoop e) :
    M.crapoBeta = 1 := by
  have hrk : M.rank = 1 := by
    rw [← rk_ground, hE, he.isNonloop.indep.rk_eq_ncard, ncard_singleton]
  rw [crapoBeta_eq_finsum_powerset, finsum_powerset_alt_rk_sdiff he.mem_ground, hE,
    Set.sdiff_self, powerset_empty, finsum_mem_singleton, ncard_empty, rk_empty, insert_empty_eq,
    he.isNonloop.indep.rk_eq_ncard, ncard_singleton, hrk]; norm_num

/-- If `M` is a finite matroid with `2 ≤ M.E.ncard` and `e` is a coloop, then `M.crapoBeta = 0`. -/
theorem IsColoop.crapoBeta_eq_zero_of_two_le_ncard [M.Finite] (he : M.IsColoop e)
    (hcard : 2 ≤ M.E.ncard) : M.crapoBeta = 0 := by
  have h1 := ncard_sdiff_singleton_add_one he.mem_ground M.ground_finite
  have hcongr : ∑ᶠ A ∈ 𝒫 (M.E \ {e}),
      (-1 : ℤ) ^ A.ncard * ((M.rk A : ℤ) - (M.rk (insert e A) : ℤ)) =
      (-1 : ℤ) * ∑ᶠ A ∈ 𝒫 (M.E \ {e}), (-1 : ℤ) ^ A.ncard := by
    rw [mul_finsum_mem]; refine finsum_mem_congr rfl fun A hA ↦ ?_
    rw [rk_insert_coloop_eq he (fun h ↦ (hA h).2 rfl), Nat.cast_add, Nat.cast_one]; ring
  rw [crapoBeta_eq_finsum_powerset, finsum_powerset_alt_rk_sdiff he.mem_ground, hcongr,
    finsum_powerset_neg_one_pow_ncard M.ground_finite.sdiff (nonempty_of_ncard_ne_zero (by omega)),
    mul_zero, mul_zero]

/-- Deletion-contraction additivity of Crapo's beta invariant at an ordinary element `e ∈ M.E`. -/
theorem crapoBeta_eq_add_of_not_isLoop_of_not_isColoop [M.Finite] (he : e ∈ M.E)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) :
    M.crapoBeta = (M ＼ {e}).crapoBeta + (M ／ {e}).crapoBeta := by
  have hnl : M.IsNonloop e := isNonloop_of_not_isLoop he hl
  have hne := sdiff_singleton_nonempty_of_not_isLoop_of_not_isColoop he hl hc
  rw [crapoBeta_eq_finsum_powerset, (M ＼ {e}).crapoBeta_eq_finsum_powerset,
    (M ／ {e}).crapoBeta_eq_finsum_powerset, delete_ground, contract_ground,
    deleteElem_rank_eq_of_not_isColoop hc, finsum_powerset_alt_rk_sdiff he]
  have hterm : ∀ A ∈ 𝒫 (M.E \ {e}),
      (-1 : ℤ) ^ A.ncard * ((M.rk A : ℤ) - (M.rk (insert e A) : ℤ)) =
      (-1 : ℤ) ^ A.ncard * ((M ＼ {e}).rk A : ℤ) +
        ((-1 : ℤ) * ((-1 : ℤ) ^ A.ncard * ((M ／ {e}).rk A : ℤ)) +
          (-1 : ℤ) * (-1 : ℤ) ^ A.ncard) := fun A hA ↦ by
    have hdel : (M ＼ {e}).rk A = M.rk A := by
      rw [delete_rk_eq, sdiff_singleton_eq_self (fun h ↦ (hA h).2 rfl)]
    have hcon := M.contract_rk_add_rk_eq {e} A
    rw [union_singleton, hnl.indep.rk_eq_ncard, ncard_singleton] at hcon
    rw [hdel, ← hcon, Nat.cast_add, Nat.cast_one]; ring
  rw [finsum_mem_congr rfl hterm, finsum_mem_add_distrib M.ground_finite.sdiff.powerset,
    finsum_mem_add_distrib M.ground_finite.sdiff.powerset, ← mul_finsum_mem, ← mul_finsum_mem,
    finsum_powerset_neg_one_pow_ncard M.ground_finite.sdiff hne, mul_zero, add_zero,
    ← hnl.contractElem_rank_add_one_eq, pow_succ]; ring

private lemma coeff_X_zero_eq_eval_pderiv (p : MvPolynomial (Fin 2) ℤ) :
    p.coeff (Finsupp.single 0 1) = MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv 0 p) := by
  have hz : (![0, 0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> rfl
  rw [hz, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]; simp

private lemma coeff_X_zero_mul (p q : MvPolynomial (Fin 2) ℤ) :
    (p * q).coeff (Finsupp.single 0 1) =
      p.coeff (Finsupp.single 0 1) * MvPolynomial.eval ![0, 0] q +
        MvPolynomial.eval ![0, 0] p * q.coeff (Finsupp.single 0 1) := by
  rw [coeff_X_zero_eq_eval_pderiv, coeff_X_zero_eq_eval_pderiv p, coeff_X_zero_eq_eval_pderiv q,
    MvPolynomial.pderiv_mul]; simp

/-- For every nonempty finite matroid `M`, `[x^1 y^0] T_M(x, y)` equals `M.crapoBeta`. -/
theorem coeff_X_zero_tuttePoly_eq_crapoBeta [M.Finite] [M.Nonempty] :
    M.tuttePoly.coeff (Finsupp.single 0 1) = M.crapoBeta := by
  revert ‹M.Nonempty›
  refine induction_ncard_ground
    (fun M _ ↦ ∀ [M.Nonempty], M.tuttePoly.coeff (Finsupp.single 0 1) = M.crapoBeta)
    (fun M _ hE hne ↦ (hne.ground_nonempty.ne_empty hE).elim) (fun M _ ⟨e, he⟩ ih _ ↦ ?_) M
  by_cases hl : M.IsLoop e
  · rw [hl.tuttePoly_eq, hl.crapoBeta_eq_zero, coeff_X_zero_eq_eval_pderiv,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by decide)]; simp
  · by_cases hc : M.IsColoop e
    · rw [hc.tuttePoly_eq, coeff_X_zero_eq_eval_pderiv, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self]
      simp only [one_mul, map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, zero_mul,
        add_zero]
      by_cases h2 : 2 ≤ M.E.ncard
      · have hs := ncard_sdiff_singleton_add_one he M.ground_finite
        have : (M ／ {e}).Nonempty :=
          ⟨by rw [contract_ground]; exact nonempty_of_ncard_ne_zero (by omega)⟩
        rw [eval_zero_zero_tuttePoly_of_nonempty, hc.crapoBeta_eq_zero_of_two_le_ncard h2]
      · have hE_sing := ground_eq_singleton_of_mem_of_not_two_le_ncard he h2
        have hcon_empty : (M ／ {e}).E = ∅ := by rw [contract_ground, hE_sing, Set.sdiff_self]
        rw [ground_eq_empty_iff.mp hcon_empty, emptyOn_tuttePoly, map_one,
          crapoBeta_eq_one_of_ground_eq_singleton hE_sing hc]
    · have hne_sdiff := sdiff_singleton_nonempty_of_not_isLoop_of_not_isColoop he hl hc
      have : (M ＼ {e}).Nonempty := ⟨by rwa [delete_ground]⟩
      have : (M ／ {e}).Nonempty := ⟨by rwa [contract_ground]⟩
      rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc,
        crapoBeta_eq_add_of_not_isLoop_of_not_isColoop he hl hc,
        AddMonoidAlgebra.coeff_add, add_apply,
        ih (M ＼ {e}) (deleteElem_ncard_lt he), ih (M ／ {e}) (contractElem_ncard_lt he)]

/-- Crapo's beta invariant is nonnegative for every finite matroid `M`. -/
theorem crapoBeta_nonneg [M.Finite] : 0 ≤ M.crapoBeta := by
  refine induction_ncard_ground (fun M _ ↦ 0 ≤ M.crapoBeta)
    (fun M _ hE ↦ by rw [ground_eq_empty_iff.mp hE, emptyOn_crapoBeta])
    (fun M _ ⟨e, he⟩ ih ↦ ?_) M
  by_cases hl : M.IsLoop e
  · rw [hl.crapoBeta_eq_zero]
  · by_cases hc : M.IsColoop e
    · by_cases h2 : 2 ≤ M.E.ncard
      · rw [hc.crapoBeta_eq_zero_of_two_le_ncard h2]
      · rw [crapoBeta_eq_one_of_ground_eq_singleton
          (ground_eq_singleton_of_mem_of_not_two_le_ncard he h2) hc]; exact zero_le_one
    · rw [crapoBeta_eq_add_of_not_isLoop_of_not_isColoop he hl hc]
      exact add_nonneg (ih (M ＼ {e}) (deleteElem_ncard_lt he))
        (ih (M ／ {e}) (contractElem_ncard_lt he))

/-- Whitney duality invariance of Crapo's beta invariant on finite matroids with `2 ≤ M.E.ncard`. -/
theorem dual_crapoBeta_eq [M.Finite] (hcard : 2 ≤ M.E.ncard) : M✶.crapoBeta = M.crapoBeta := by
  revert hcard
  refine induction_ncard_ground (fun M _ ↦ 2 ≤ M.E.ncard → M✶.crapoBeta = M.crapoBeta)
    (fun _ _ hE h2 ↦ by rw [hE, ncard_empty] at h2; omega) (fun M _ ⟨e, he⟩ ih h2 ↦ ?_) M
  have hcard_dual : 2 ≤ M✶.E.ncard := by rwa [dual_ground]
  by_cases hlc : ∃ x, M.IsLoop x ∨ M.IsColoop x
  · rcases hlc with ⟨x, hlx | hcx⟩
    · rw [hlx.crapoBeta_eq_zero, hlx.dual_isColoop.crapoBeta_eq_zero_of_two_le_ncard hcard_dual]
    · rw [hcx.crapoBeta_eq_zero_of_two_le_ncard h2, hcx.dual_isLoop.crapoBeta_eq_zero]
  · push Not at hlc
    have hl_d : ∀ x, ¬ M✶.IsLoop x := fun x ↦ by rw [dual_isLoop_iff_isColoop]; exact (hlc x).2
    have hc_d : ∀ x, ¬ M✶.IsColoop x := fun x ↦ by rw [dual_isColoop_iff_isLoop]; exact (hlc x).1
    rw [crapoBeta_eq_add_of_not_isLoop_of_not_isColoop (M := M✶) he (hl_d e) (hc_d e),
      crapoBeta_eq_add_of_not_isLoop_of_not_isColoop he (hlc e).1 (hlc e).2, ← dual_contract,
      ← dual_delete]
    have h1 := ncard_sdiff_singleton_add_one he M.ground_finite
    by_cases h3 : 3 ≤ M.E.ncard
    · rw [ih (M ／ {e}) (contractElem_ncard_lt he) (by rw [contract_ground]; omega),
        ih (M ＼ {e}) (deleteElem_ncard_lt he) (by rw [delete_ground]; omega), add_comm]
    · obtain ⟨f, hf⟩ := ncard_eq_one.mp (show (M.E \ {e}).ncard = 1 by omega)
      have hdel_E : (M ＼ {e}).E = {f} := by rw [delete_ground, hf]
      have hcon_E : (M ／ {e}).E = {f} := by rw [contract_ground, hf]
      have hdel_dE : (M✶ ＼ {e}).E = {f} := by rw [delete_ground, dual_ground, hf]
      have hcon_dE : (M✶ ／ {e}).E = {f} := by rw [contract_ground, dual_ground, hf]
      rw [dual_contract, dual_delete,
        crapoBeta_eq_one_of_ground_eq_singleton hdel_dE
          ((single_element_isLoop_or_isColoop hdel_dE).resolve_left
            fun hlf ↦ hl_d f (delete_isLoop_iff.mp hlf).1),
        ((single_element_isLoop_or_isColoop hcon_dE).resolve_right
          fun hcf ↦ hc_d f (contract_isColoop_iff.mp hcf).1).crapoBeta_eq_zero,
        crapoBeta_eq_one_of_ground_eq_singleton hdel_E
          ((single_element_isLoop_or_isColoop hdel_E).resolve_left
            fun hlf ↦ (hlc f).1 (delete_isLoop_iff.mp hlf).1),
        ((single_element_isLoop_or_isColoop hcon_E).resolve_right
          fun hcf ↦ (hlc f).2 (contract_isColoop_iff.mp hcf).1).crapoBeta_eq_zero]

/-- Separator vanishing for Crapo's beta invariant on a disjoint sum of nonempty finite matroids. -/
theorem disjointSum_crapoBeta_eq_zero [M.Finite] [N.Finite] (h : Disjoint M.E N.E)
    [M.Nonempty] [N.Nonempty] : (M.disjointSum N h).crapoBeta = 0 := by
  have : (M.disjointSum N h).Nonempty :=
    ⟨M.disjointSum_ground_eq (N := N) (h := h) ▸ M.ground_nonempty.inl⟩
  rw [← coeff_X_zero_tuttePoly_eq_crapoBeta, disjointSum_tuttePoly, coeff_X_zero_mul,
    eval_zero_zero_tuttePoly_of_nonempty, eval_zero_zero_tuttePoly_of_nonempty, mul_zero, zero_mul,
    add_zero]

/-- Crapo's beta invariant vanishes when a finite matroid admits a nontrivial proper separator. -/
theorem IsSeparator.crapoBeta_eq_zero [M.Finite] {S : Set α} (hS : M.IsSeparator S)
    (hne₁ : S.Nonempty) (hne₂ : (M.E \ S).Nonempty) : M.crapoBeta = 0 := by
  have : (M ↾ S).Finite := ⟨M.ground_finite.subset hS.subset_ground⟩
  have : (M ↾ (M.E \ S)).Finite := ⟨M.ground_finite.subset sdiff_subset⟩
  have : (M ↾ S).Nonempty := ⟨hne₁⟩
  have : (M ↾ (M.E \ S)).Nonempty := ⟨hne₂⟩
  exact (congr_arg crapoBeta hS.eq_disjointSum).trans
    (disjointSum_crapoBeta_eq_zero disjoint_sdiff_right)

/-- Positivity of Crapo's beta invariant implies connectedness of any finite matroid. -/
theorem connected_of_crapoBeta_pos [M.Finite] (hβ : 0 < M.crapoBeta) : M.Connected :=
  ⟨fun X hX ↦ by
    rw [or_iff_not_imp_left]
    intro hne
    refine Subset.antisymm hX.subset_ground (by_contra fun hnot ↦ ?_)
    obtain ⟨x, hxE, hxX⟩ := not_subset.mp hnot
    exact hβ.ne' (hX.crapoBeta_eq_zero (ne_empty_iff_nonempty.mp hne) ⟨x, hxE, hxX⟩)⟩

private lemma unif_not_isLoop_of_pos {k n : ℕ} (hk : 1 ≤ k) (x : Fin (n + 1)) :
    ¬ (unif k (n + 1)).IsLoop x := by
  rw [not_isLoop_iff (by simp), ← indep_singleton, unif_indep_iff, encard_singleton]
  exact Nat.cast_le.mpr hk

private lemma unif_not_isColoop_of_le {k n : ℕ} (hkn : k ≤ n) (x : Fin (n + 1)) :
    ¬ (unif k (n + 1)).IsColoop x := by
  rw [isColoop_iff_forall_mem_isBase]; push Not
  have hsub_card : (univ \ {x} : Set (Fin (n + 1))).encard = n := by
    rw [← (Set.toFinite _).cast_ncard_eq, Nat.cast_inj]
    have h1 := ncard_sdiff_singleton_add_one (mem_univ x) (Set.toFinite _)
    have h2 : (univ : Set (Fin (n + 1))).ncard = n + 1 := by simp
    omega
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_encard_eq (s := univ \ {x})
    (hsub_card ▸ Nat.cast_le.mpr hkn)
  exact ⟨B, (unif_isBase_iff (Nat.le_succ_of_le hkn)).mpr hBcard, fun hxB ↦ (hBsub hxB).2 rfl⟩

private lemma unif_zero_isLoop {n : ℕ} (x : Fin n) : (unif 0 n).IsLoop x := by
  rw [unif_def, unifOn_zero, loopyOn_isLoop_iff]; exact mem_univ x

private lemma unif_diag_isColoop {n : ℕ} (x : Fin n) : (unif n n).IsColoop x := by
  rw [unif_def, unifOn_eq_freeOn (by simp), ← dual_isLoop_iff_isColoop,
    freeOn_dual_eq, loopyOn_isLoop_iff]; exact mem_univ x

/-- Uniform matroid formula for Crapo's beta invariant: for `1 ≤ k` and `k + 1 ≤ n`,
`β(U_{k,n}) = (n - 2).choose (k - 1)`. -/
theorem unif_crapoBeta {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (unif k n).crapoBeta = (Nat.choose (n - 2) (k - 1) : ℤ) := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · omega
    · let e0 : Fin (m + 2) := 0
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [crapoBeta_eq_add_of_not_isLoop_of_not_isColoop (mem_univ e0)
          (unif_not_isLoop_of_pos hk e0) (unif_not_isColoop_of_le (by omega) e0),
        (unifDeleteElemIso (j + 1) (m + 1) e0).crapoBeta_eq,
        (unifContractElemIso j (m + 1) e0).crapoBeta_eq]
      rcases m with _ | m'
      · obtain rfl : j = 0 := by omega
        have hE1 : (unif 1 1).E = {(0 : Fin 1)} := by ext x; simp [Fin.eq_zero x]
        rw [crapoBeta_eq_one_of_ground_eq_singleton hE1 (unif_diag_isColoop 0),
          (unif_zero_isLoop (0 : Fin 1)).crapoBeta_eq_zero]; simp
      · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
        · rw [ih (by omega) (by omega), (unif_zero_isLoop (0 : Fin (m' + 2))).crapoBeta_eq_zero]
          simp
        · rcases eq_or_lt_of_le (show j + 1 ≤ m' + 2 by omega) with h_eq | h_lt
          · obtain rfl : j = m' + 1 := by omega
            rw [(unif_diag_isColoop (0 : Fin (m' + 2))).crapoBeta_eq_zero_of_two_le_ncard (by simp),
              ih (by omega) (by omega), zero_add]; simp
          · rw [ih (by omega) h_lt, ih hj_pos (by omega)]
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj_pos
            rw [show m' + 1 + 2 - 2 = m' + 1 by omega, show m' + 2 - 2 = m' by omega,
              show r + 1 + 1 - 1 = r + 1 by omega, Nat.add_sub_cancel, ← Nat.cast_add,
              add_comm (m'.choose _), ← Nat.choose_succ_succ m' r]

end CrapoBeta

end Matroid
