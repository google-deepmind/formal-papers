module

public import PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Grid
public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold

/-!
# Freudenthal–Kuhn Complex, Partner Reflection, and Weak Pseudomanifold Structure

Partner simplex reflection `kuhnPartner` across codimension-one ridges, ridge classification for
Kuhn simplices, the Freudenthal–Kuhn simplicial precomplex $\mathcal{K}_{d, N}$
(`PreAbstractSimplicialComplex.kuhnComplex`), face finiteness, purity, weak $d$-pseudomanifold
structure, and coordinate-hyperplane localization of boundary $d$-ridges.

## Main declarations

- `kuhnPartner`, `kuhnPartner_zero`, `kuhnPartner_last`, `kuhnPartner_castSucc_succ`: partner
  reflection across the `k`-th ridge of a Kuhn `(n + 1)`-simplex.
- `PreAbstractSimplicialComplex.kuhnComplex`,
  `PreAbstractSimplicialComplex.gridKuhnSimplexFinset_mem_kuhnComplex`,
  `PreAbstractSimplicialComplex.mem_kuhnComplex_and_card_eq_iff`,
  `PreAbstractSimplicialComplex.finite_faces_kuhnComplex`,
  `PreAbstractSimplicialComplex.isPure_kuhnComplex`,
  `PreAbstractSimplicialComplex.faces_kuhnComplex_zero_dim`: the Freudenthal–Kuhn simplicial
  precomplex $\mathcal{K}_{d, N}$ and its facet structure.
- `PreAbstractSimplicialComplex.exists_erase_of_subset_gridKuhnSimplexFinset`,
  `PreAbstractSimplicialComplex.incidentFacets_erase_subset_or_eq`,
  `PreAbstractSimplicialComplex.isWeakPseudomanifold_kuhnComplex`,
  `PreAbstractSimplicialComplex.exists_weight_eq_zero_of_isBoundaryRidge_kuhnComplex`: ridge
  incidence classification, weak $d$-pseudomanifold structure, and coordinate-hyperplane
  localization of boundary ridges.
-/

@[expose] public section

section KuhnPseudomanifoldAndBoundary

private lemma single_one_int_inj {m : ℕ} {a c : Fin m}
    (h : (Pi.single a (1 : ℤ) : Fin m → ℤ) = Pi.single c (1 : ℤ)) : a = c := by
  by_contra hne
  have happ := congrFun h a
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at happ; omega

private lemma eq_id_of_strictMono_sum {m : ℕ} {f : Fin m → Fin m}
    (hfinj : Function.Injective f)
    {s₁ s₂ : Fin m → ℤ} (hs₁ : StrictMono s₁) (hs₂ : StrictMono s₂)
    (heq : ∀ j : Fin m, s₁ j = s₂ (f j)) : f = id := by
  refine StrictMono.eq_id fun j₁ j₂ hj12 ↦ ?_
  by_contra hnot
  have hfj_lt : f j₂ < f j₁ := lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hj12.ne (hfinj h.symm)
  have h1 := hs₁ hj12; have h2 := hs₂ hfj_lt
  rw [heq j₁, heq j₂] at h1; omega

private def kuhnInteriorIdx {n : ℕ} {k : Fin (n + 2)} (h0 : k ≠ 0) (hlast : k ≠ Fin.last (n + 1)) :
    Fin n :=
  ⟨(k : ℕ) - 1, by
    have := Fin.val_ne_zero_iff.mpr h0; have : (k : ℕ) ≠ n + 1 := fun h ↦ hlast (Fin.ext h)
    have := k.isLt; omega⟩

private lemma kuhnInteriorIdx_castSucc_succ {n : ℕ} {k : Fin (n + 2)}
    (h0 : k ≠ 0) (hlast : k ≠ Fin.last (n + 1)) :
    (kuhnInteriorIdx h0 hlast).castSucc.succ = k := by
  ext; simp [kuhnInteriorIdx]; have := Fin.val_ne_zero_iff.mpr h0; omega

/-- Partner Kuhn `(n + 1)`-simplex across the `k`-th ridge of `(b, π)`: shifting `b` and rotating
`π` at the extremal vertices `0` and `Fin.last (n + 1)`, and swapping the adjacent entries
`q.castSucc` and `q.succ` at an interior vertex `k = q.castSucc.succ`. -/
def kuhnPartner {n : ℕ} (b : Fin (n + 1) → ℤ) (π : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 2)) : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin (n + 1)) :=
  if h0 : k = 0 then (b + Pi.single (π 0) 1, π * finRotate (n + 1))
  else if hlast : k = Fin.last (n + 1) then
    (b - Pi.single (π (Fin.last n)) 1, π * (finRotate (n + 1)).symm)
  else
    let q : Fin n := ⟨(k : ℕ) - 1, by
      have := Fin.val_ne_zero_iff.mpr h0; have : (k : ℕ) ≠ n + 1 := fun h ↦ hlast (Fin.ext h)
      have := k.isLt; omega⟩
    (b, π * Equiv.swap q.castSucc q.succ)

/-- Evaluation of `kuhnPartner` at the initial vertex `0`. -/
@[simp, grind =]
theorem kuhnPartner_zero {n : ℕ} (b : Fin (n + 1) → ℤ) (π : Equiv.Perm (Fin (n + 1))) :
    kuhnPartner b π 0 = (b + Pi.single (π 0) 1, π * finRotate (n + 1)) := by
  simp [kuhnPartner]

/-- Evaluation of `kuhnPartner` at the final vertex `Fin.last (n + 1)`. -/
@[simp, grind =]
theorem kuhnPartner_last {n : ℕ} (b : Fin (n + 1) → ℤ) (π : Equiv.Perm (Fin (n + 1))) :
    kuhnPartner b π (Fin.last (n + 1)) =
      (b - Pi.single (π (Fin.last n)) 1, π * (finRotate (n + 1)).symm) := by
  simp [kuhnPartner, Fin.last_pos.ne']

/-- Evaluation of `kuhnPartner` at an interior vertex `q.castSucc.succ`. -/
@[simp, grind =]
theorem kuhnPartner_castSucc_succ {n : ℕ} (b : Fin (n + 1) → ℤ) (π : Equiv.Perm (Fin (n + 1)))
    (q : Fin n) :
    kuhnPartner b π q.castSucc.succ = (b, π * Equiv.swap q.castSucc q.succ) := by
  have h0 : q.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
  have hlast : q.castSucc.succ ≠ Fin.last (n + 1) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp only [kuhnPartner, h0, hlast, ↓reduceDIte]
  have hq : (⟨(q.castSucc.succ : ℕ) - 1, by
      have := Fin.val_ne_zero_iff.mpr h0; have : (q.castSucc.succ : ℕ) ≠ n + 1 := fun h ↦
        hlast (Fin.ext h)
      have := q.castSucc.succ.isLt; omega⟩ : Fin n) = q := by
    ext; simp
  rw [hq]

private def kuhnPartnerIndex {n : ℕ} (k : Fin (n + 2)) : Fin (n + 2) :=
  if k = 0 then Fin.last (n + 1) else if k = Fin.last (n + 1) then 0 else k

private lemma kuhnPartner_ne_self {n : ℕ} (b : Fin (n + 1) → ℤ) (π : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 2)) : kuhnPartner b π k ≠ (b, π) := by
  by_cases h0 : k = 0
  · subst h0; intro heq
    have h1 : b + Pi.single (π 0) (1 : ℤ) = b := by simpa using congrArg Prod.fst heq
    have happ := congrFun h1 (π 0); simp only [Pi.add_apply, Pi.single_eq_same] at happ; omega
  · by_cases hlast : k = Fin.last (n + 1)
    · subst hlast; intro heq
      have h1 : b - Pi.single (π (Fin.last n)) (1 : ℤ) = b := by simpa using congrArg Prod.fst heq
      have happ := congrFun h1 (π (Fin.last n))
      simp only [Pi.sub_apply, Pi.single_eq_same] at happ; omega
    · intro heq
      let q := kuhnInteriorIdx h0 hlast
      have hkq : k = q.castSucc.succ := (kuhnInteriorIdx_castSucc_succ h0 hlast).symm
      have hp2 : π * Equiv.swap q.castSucc q.succ = π := by
        simpa [hkq] using congrArg Prod.snd heq
      have happ := Equiv.congr_fun hp2 q.castSucc
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at happ
      exact Fin.castSucc_lt_succ.ne' (π.injective happ)

private lemma kuhnVertex_kuhnPartner_succAbove {n : ℕ} (b : Fin (n + 1) → ℤ)
    (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 2)) (j : Fin (n + 1)) :
    kuhnVertex (kuhnPartner b π k).1 (kuhnPartner b π k).2
      ((kuhnPartnerIndex k).succAbove j) = kuhnVertex b π (k.succAbove j) := by
  by_cases h0 : k = 0
  · subst h0
    simp only [kuhnPartner_zero, kuhnPartnerIndex, ↓reduceIte, Fin.succAbove_zero,
      Fin.succAbove_last]
    ext r; by_cases hr : r = π 0
    · subst hr
      have hrot : (finRotate (n + 1)).symm 0 = Fin.last n :=
        (finRotate (n + 1)).symm_apply_eq.mpr finRotate_last.symm
      simp only [kuhnVertex_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, π.symm_apply_apply,
        hrot, Fin.val_zero, Fin.val_succ, Fin.val_last, Fin.val_castSucc, Pi.add_apply,
        Pi.single_eq_same]
      have := j.isLt; split_ifs <;> omega
    · have hsymm : π.symm r ≠ 0 := fun h ↦ hr (by rw [← h, π.apply_symm_apply])
      have hrot := coe_finRotate_symm_of_ne_zero hsymm
      have := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hsymm)
      simp only [kuhnVertex_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, hrot, Fin.val_succ,
        Fin.val_castSucc, Pi.add_apply, Pi.single_eq_of_ne hr, add_zero]
      split_ifs <;> omega
  · by_cases hlast : k = Fin.last (n + 1)
    · subst hlast
      have h0' : (Fin.last (n + 1) : Fin (n + 2)) ≠ 0 := Fin.last_pos.ne'
      simp only [kuhnPartner_last, kuhnPartnerIndex, h0', ↓reduceIte, Fin.succAbove_zero,
        Fin.succAbove_last]
      ext r; by_cases hr : r = π (Fin.last n)
      · subst hr
        simp only [kuhnVertex_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_symm,
          π.symm_apply_apply, finRotate_last, Fin.val_zero, Fin.val_succ, Fin.val_last,
          Fin.val_castSucc, Pi.sub_apply, Pi.single_eq_same]
        have := j.isLt; split_ifs <;> omega
      · have hsymm : π.symm r ≠ Fin.last n := fun h ↦ hr (by rw [← h, π.apply_symm_apply])
        simp only [kuhnVertex_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_symm,
          coe_finRotate_of_ne_last hsymm, Fin.val_succ, Fin.val_castSucc, Pi.sub_apply,
          Pi.single_eq_of_ne hr, sub_zero]
        split_ifs <;> omega
    · let q := kuhnInteriorIdx h0 hlast
      have hkq : k = q.castSucc.succ := (kuhnInteriorIdx_castSucc_succ h0 hlast).symm
      have hne : k.succAbove j ≠ q.castSucc.succ := hkq ▸ Fin.succAbove_ne k j
      have hr_val : (k.succAbove j : ℕ) ≠ (q : ℕ) + 1 := Fin.val_ne_of_ne hne
      have hp : kuhnPartner b π k = (b, π * Equiv.swap q.castSucc q.succ) := by
        rw [hkq, kuhnPartner_castSucc_succ]
      simp only [hp, kuhnPartnerIndex, h0, hlast, ↓reduceIte]
      ext r; simp only [kuhnVertex_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
        Equiv.symm_swap]
      congr 1; refine if_congr ?_ rfl rfl
      by_cases h1 : π.symm r = q.castSucc
      · rw [h1, Equiv.swap_apply_left, Fin.val_succ, Fin.val_castSucc]; omega
      · by_cases h2 : π.symm r = q.succ
        · rw [h2, Equiv.swap_apply_right, Fin.val_castSucc, Fin.val_succ]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma perm_eq_of_eq_off_one {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin (n + 1))} (m : Fin (n + 1))
    (h : ∀ i : Fin (n + 1), i ≠ m → σ₁ i = σ₂ i) : σ₁ = σ₂ :=
  Equiv.ext fun i ↦ by
    by_cases him : i = m
    · subst him; obtain ⟨j, hj⟩ := σ₁.surjective (σ₂ i)
      exact if hji : j = i then hji ▸ hj
        else False.elim (hji (σ₂.injective ((h j hji).symm.trans hj)))
    · exact h i him

private lemma kuhnVertex_eq_of_succAbove_zero_eq {n : ℕ}
    {b₁ b₂ : Fin (n + 1) → ℤ} {π₁ π₂ : Equiv.Perm (Fin (n + 1))}
    (heq : ∀ j : Fin (n + 1), kuhnVertex b₁ π₁ j.succ = kuhnVertex b₂ π₂ j.succ) :
    b₂ = b₁ ∧ π₂ = π₁ := by
  have hlast := heq (Fin.last n)
  rw [Fin.succ_last, kuhnVertex_last, kuhnVertex_last] at hlast
  have hb : b₁ = b₂ := funext fun r ↦ by have hr := congrFun hlast r; omega
  subst hb; refine ⟨rfl, (perm_eq_of_eq_off_one 0 fun i hi ↦ ?_).symm⟩
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
  refine single_one_int_inj ?_
  have hcast : j.succ.castSucc = j.castSucc.succ := (Fin.castSucc_succ j).symm
  rw [← kuhnVertex_succ_sub_castSucc b₁ π₁ j.succ, ← kuhnVertex_succ_sub_castSucc b₁ π₂ j.succ,
    heq j.succ, hcast, heq j.castSucc]

private lemma kuhnVertex_eq_of_succAbove_last_eq {n : ℕ}
    {b₁ b₂ : Fin (n + 1) → ℤ} {π₁ π₂ : Equiv.Perm (Fin (n + 1))}
    (heq : ∀ j : Fin (n + 1), kuhnVertex b₁ π₁ j.castSucc = kuhnVertex b₂ π₂ j.castSucc) :
    b₂ = b₁ ∧ π₂ = π₁ := by
  have hb : b₁ = b₂ := by simpa using heq 0
  subst hb; refine ⟨rfl, (perm_eq_of_eq_off_one (Fin.last n) fun i hi ↦ ?_).symm⟩
  let j : Fin n := ⟨i, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (Fin.val_ne_of_ne hi)⟩
  change π₁ j.castSucc = π₂ j.castSucc
  refine single_one_int_inj ?_
  rw [← kuhnVertex_succ_sub_castSucc b₁ π₁ j.castSucc,
    ← kuhnVertex_succ_sub_castSucc b₁ π₂ j.castSucc, ← Fin.castSucc_succ j, heq j.succ,
    heq j.castSucc]

private lemma kuhnVertex_eq_or_swap_of_succAbove_interior_eq {n : ℕ}
    {b₁ b₂ : Fin (n + 1) → ℤ} {π₁ π₂ : Equiv.Perm (Fin (n + 1))}
    {k : Fin (n + 2)} (h0 : k ≠ 0) (hlast : k ≠ Fin.last (n + 1))
    (heq : ∀ j : Fin (n + 1),
      kuhnVertex b₁ π₁ (k.succAbove j) = kuhnVertex b₂ π₂ (k.succAbove j)) :
    (b₂ = b₁ ∧ π₂ = π₁) ∨
      (b₂ = (kuhnPartner b₁ π₁ k).1 ∧ π₂ = (kuhnPartner b₁ π₁ k).2) := by
  have h0_eq : k.succAbove 0 = 0 :=
    Fin.succAbove_of_castSucc_lt k 0 (by simpa using Fin.pos_iff_ne_zero.mpr h0)
  have hb : b₁ = b₂ := by have hzero := heq 0; rw [h0_eq] at hzero; simpa using hzero
  subst hb
  let q := kuhnInteriorIdx h0 hlast
  have hkq : k = q.castSucc.succ := (kuhnInteriorIdx_castSucc_succ h0 hlast).symm
  have hoff : ∀ i : Fin (n + 1), i ≠ q.castSucc → i ≠ q.succ → π₁ i = π₂ i := fun i hi1 hi2 ↦ by
    obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq (x := i.castSucc) (y := k)
      (fun h ↦ hi2 (Fin.ext (by simpa [hkq] using congrArg Fin.val h)))
    obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq (x := i.succ) (y := k)
      (fun h ↦ hi1 (Fin.succ_injective _ (h.trans hkq)))
    refine single_one_int_inj ?_
    rw [← kuhnVertex_succ_sub_castSucc b₁ π₁ i, ← kuhnVertex_succ_sub_castSucc b₁ π₂ i,
      ← hj₁, ← hj₂, heq j₁, heq j₂]
  have hmem : π₂ q.castSucc = π₁ q.castSucc ∨ π₂ q.castSucc = π₁ q.succ := by
    obtain ⟨i, hi⟩ := π₁.surjective (π₂ q.castSucc)
    by_cases hi1 : i = q.castSucc
    · exact Or.inl (hi1 ▸ hi.symm)
    · exact if hi2 : i = q.succ then Or.inr (hi2 ▸ hi.symm)
      else False.elim (hi1 (π₂.injective ((hoff i hi1 hi2).symm.trans hi)))
  rcases hmem with hsame | hswap
  · refine Or.inl ⟨rfl, (perm_eq_of_eq_off_one q.succ fun i hi2 ↦ ?_).symm⟩
    exact if hi1 : i = q.castSucc then hi1 ▸ hsame.symm else hoff i hi1 hi2
  · right
    rw [hkq, kuhnPartner_castSucc_succ]
    refine ⟨rfl, (perm_eq_of_eq_off_one q.succ fun i hi2 ↦ ?_).symm⟩
    by_cases hi1 : i = q.castSucc
    · subst hi1; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact hswap.symm
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi1 hi2]; exact hoff i hi1 hi2

private lemma kuhnRidge_eq_classification {n : ℕ}
    {b₁ b₂ : Fin (n + 1) → ℤ} {π₁ π₂ : Equiv.Perm (Fin (n + 1))}
    {k₁ k₂ : Fin (n + 2)}
    (hridge : Set.range (kuhnVertex b₁ π₁ ∘ k₁.succAbove) =
              Set.range (kuhnVertex b₂ π₂ ∘ k₂.succAbove)) :
    (b₂ = b₁ ∧ π₂ = π₁) ∨
      (b₂ = (kuhnPartner b₁ π₁ k₁).1 ∧ π₂ = (kuhnPartner b₁ π₁ k₁).2) := by
  have hsub : ∀ j : Fin (n + 1), ∃ m : Fin (n + 1),
      kuhnVertex b₁ π₁ (k₁.succAbove j) = kuhnVertex b₂ π₂ (k₂.succAbove m) := fun j ↦ by
    obtain ⟨m, hm⟩ := hridge ▸ Set.mem_range_self j; exact ⟨m, hm.symm⟩
  choose g hg using hsub
  have hginj : Function.Injective g := fun j₁ j₂ hgj ↦
    Fin.succAbove_right_injective (kuhnVertex_injective b₁ π₁ (by rw [hg j₁, hg j₂, hgj]))
  have hgid : g = id := eq_id_of_strictMono_sum hginj
    ((strictMono_sum_kuhnVertex b₁ π₁).comp (Fin.strictMono_succAbove k₁))
    ((strictMono_sum_kuhnVertex b₂ π₂).comp (Fin.strictMono_succAbove k₂))
    (fun j ↦ congrArg (fun v : Fin (n + 1) → ℤ ↦ ∑ r, v r) (hg j))
  have hf_eq : ∀ j : Fin (n + 1),
      kuhnVertex b₁ π₁ (k₁.succAbove j) = kuhnVertex b₂ π₂ (k₂.succAbove j) := fun j ↦ by
    simpa [hgid] using hg j
  have hdiff : ∀ j : Fin (n + 1),
      (k₁.succAbove j : ℤ) - (k₁.succAbove 0 : ℤ) =
        (k₂.succAbove j : ℤ) - (k₂.succAbove 0 : ℤ) := fun j ↦ by
    have hsj := congrArg (fun v : Fin (n + 1) → ℤ ↦ ∑ r, v r) (hf_eq j)
    have hs0 := congrArg (fun v : Fin (n + 1) → ℤ ↦ ∑ r, v r) (hf_eq 0)
    simp only [sum_kuhnVertex] at hsj hs0; omega
  have hspan_val : ∀ k : Fin (n + 2),
      (k = 0 ∨ k = Fin.last (n + 1) →
        (k.succAbove (Fin.last n) : ℤ) - (k.succAbove 0 : ℤ) = (n : ℤ)) ∧
      (k ≠ 0 → k ≠ Fin.last (n + 1) →
        (k.succAbove (Fin.last n) : ℤ) - (k.succAbove 0 : ℤ) = (n : ℤ) + 1) := fun k ↦
    ⟨by rintro (rfl | rfl) <;> simp, fun hk0 hkl ↦ by
      have hk_pos := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hk0)
      have hk_lt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (Fin.val_ne_of_ne hkl)
      rw [Fin.succAbove_of_castSucc_lt k 0 (Fin.lt_def.mpr hk_pos),
        Fin.succAbove_of_le_castSucc k (Fin.last n) (Fin.le_def.mpr (by simp; omega)),
        Fin.succ_last]
      simp⟩
  by_cases hk1_ext : k₁ = 0 ∨ k₁ = Fin.last (n + 1)
  · have hk2_ext : k₂ = 0 ∨ k₂ = Fin.last (n + 1) := by
      by_contra hnot; push Not at hnot
      have v1 := (hspan_val k₁).1 hk1_ext; have v2 := (hspan_val k₂).2 hnot.1 hnot.2
      have hd := hdiff (Fin.last n); omega
    rcases hk1_ext with rfl | rfl <;> rcases hk2_ext with rfl | rfl
    · exact Or.inl (kuhnVertex_eq_of_succAbove_zero_eq (by simpa using hf_eq))
    · refine Or.inr (kuhnVertex_eq_of_succAbove_last_eq fun j ↦ ?_)
      have h := kuhnVertex_kuhnPartner_succAbove b₁ π₁ 0 j
      simp only [kuhnPartnerIndex, ↓reduceIte, Fin.succAbove_last, Fin.succAbove_zero] at h
      exact h.trans (by simpa using hf_eq j)
    · refine Or.inr (kuhnVertex_eq_of_succAbove_zero_eq fun j ↦ ?_)
      have h := kuhnVertex_kuhnPartner_succAbove b₁ π₁ (Fin.last (n + 1)) j
      simp only [kuhnPartnerIndex, Fin.last_pos.ne', ↓reduceIte, Fin.succAbove_zero,
        Fin.succAbove_last] at h
      exact h.trans (by simpa using hf_eq j)
    · exact Or.inl (kuhnVertex_eq_of_succAbove_last_eq (by simpa using hf_eq))
  · push Not at hk1_ext
    have hk2_int : k₂ ≠ 0 ∧ k₂ ≠ Fin.last (n + 1) := by
      by_contra hnot
      have v1 := (hspan_val k₁).2 hk1_ext.1 hk1_ext.2
      have v2 := (hspan_val k₂).1 (by tauto)
      have hd := hdiff (Fin.last n); omega
    have h10 := Fin.succAbove_of_castSucc_lt k₁ 0
      (Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hk1_ext.1)))
    have h20 := Fin.succAbove_of_castSucc_lt k₂ 0
      (Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hk2_int.1)))
    have hsa : ∀ j : Fin (n + 1), k₁.succAbove j = k₂.succAbove j := fun j ↦ by
      have hd := hdiff j; rw [h10, h20] at hd; apply Fin.ext; simp at hd; omega
    have hk21 : k₂ = k₁ := by
      by_contra hne
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      exact Fin.succAbove_ne k₁ j ((hsa j).trans hj)
    subst hk21; exact kuhnVertex_eq_or_swap_of_succAbove_interior_eq hk1_ext.1 hk1_ext.2 hf_eq

private lemma not_isGridKuhnSimplex_kuhnPartner_imp {n N : ℕ}
    {b : Fin (n + 1) → ℤ} {π : Equiv.Perm (Fin (n + 1))}
    (hgrid : IsGridKuhnSimplex (n + 1) N b π) (k : Fin (n + 2))
    (hnot : ¬ IsGridKuhnSimplex (n + 1) N (kuhnPartner b π k).1 (kuhnPartner b π k).2) :
    ∃ i : Fin (n + 2), ∀ j : Fin (n + 1),
      kuhnBarycentricWeight (n + 1) N (kuhnVertex b π (k.succAbove j)) i = 0 := by
  have hbad : ¬ IsCumulativeGridPoint (n + 1) N
      (kuhnVertex (kuhnPartner b π k).1 (kuhnPartner b π k).2 (kuhnPartnerIndex k)) := by
    intro hok; apply hnot; intro m; by_cases hm : m = kuhnPartnerIndex k
    · exact hm ▸ hok
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
      rw [kuhnVertex_kuhnPartner_succAbove]; exact hgrid (k.succAbove j)
  rw [isCumulativeGridPoint_iff_forall_kuhnBarycentricWeight_nonneg] at hbad
  push Not at hbad
  obtain ⟨i, hi_neg⟩ := hbad
  refine ⟨i, fun j ↦ ?_⟩
  have hw_nonneg : 0 ≤ kuhnBarycentricWeight (n + 1) N (kuhnVertex b π (k.succAbove j)) i :=
    isCumulativeGridPoint_iff_forall_kuhnBarycentricWeight_nonneg.mp (hgrid (k.succAbove j)) i
  by_cases h0 : k = 0
  · subst h0
    have hv' : kuhnVertex (kuhnPartner b π 0).1 (kuhnPartner b π 0).2 (kuhnPartnerIndex 0) =
        fun r ↦ kuhnVertex b π (0 : Fin (n + 1)).succ r + 1 := by
      rw [show kuhnPartnerIndex (0 : Fin (n + 2)) = Fin.last (n + 1) by rfl, kuhnVertex_last,
        kuhnPartner_zero]
      ext r; simp only [Pi.add_apply, kuhnVertex_apply, Fin.val_succ, Fin.val_zero]
      by_cases hr : r = π 0
      · subst hr; simp [π.symm_apply_apply]
      · have := Fin.val_ne_zero_iff.mpr fun h ↦ hr (by rw [← h, π.apply_symm_apply])
        rw [Pi.single_eq_of_ne hr]; split_ifs <;> omega
    rw [hv'] at hi_neg
    have hv1 := isCumulativeGridPoint_iff_forall_kuhnBarycentricWeight_nonneg.mp
      (hgrid (0 : Fin (n + 1)).succ) i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succAbove_zero] at hw_nonneg ⊢
      rw [kuhnBarycentricWeight_succ_last] at hi_neg hv1 hw_nonneg ⊢
      have : kuhnVertex b π (0 : Fin (n + 1)).succ (Fin.last n) ≤
          kuhnVertex b π j.succ (Fin.last n) := by
        simp only [kuhnVertex_apply, Fin.val_succ, Fin.val_zero]; split_ifs <;> omega
      omega
    | cast i' =>
      exfalso
      cases i' using Fin.cases with
      | zero =>
        change kuhnBarycentricWeight (n + 1) N _ 0 < 0 at hi_neg
        change 0 ≤ kuhnBarycentricWeight (n + 1) N _ 0 at hv1
        rw [kuhnBarycentricWeight_succ_zero] at hi_neg hv1; omega
      | succ j' =>
        rw [Fin.castSucc_succ j', kuhnBarycentricWeight_succ_succ_castSucc] at hi_neg hv1; omega
  · by_cases hlast : k = Fin.last (n + 1)
    · subst hlast
      have h0' : (Fin.last (n + 1) : Fin (n + 2)) ≠ 0 := Fin.last_pos.ne'
      have hv' : kuhnVertex (kuhnPartner b π (Fin.last (n + 1))).1
          (kuhnPartner b π (Fin.last (n + 1))).2 (kuhnPartnerIndex (Fin.last (n + 1))) =
          fun r ↦ kuhnVertex b π (Fin.last n).castSucc r - 1 := by
        rw [show kuhnPartnerIndex (Fin.last (n + 1)) = 0 by simp [kuhnPartnerIndex, h0'],
          kuhnVertex_zero, kuhnPartner_last]
        ext r; simp only [Pi.sub_apply, kuhnVertex_apply, Fin.val_castSucc, Fin.val_last]
        by_cases hr : r = π (Fin.last n)
        · subst hr; simp [π.symm_apply_apply]
        · have hne : (π.symm r : ℕ) ≠ n := fun h ↦
            hr (by rw [← π.apply_symm_apply r]; exact congrArg π (Fin.ext h))
          have hlt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (π.symm r).isLt) hne
          simp only [Pi.single_eq_of_ne hr, hlt, ↓reduceIte]; omega
      rw [hv'] at hi_neg
      have hvn := isCumulativeGridPoint_iff_forall_kuhnBarycentricWeight_nonneg.mp
        (hgrid (Fin.last n).castSucc) i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.succAbove_last] at hw_nonneg ⊢
        rw [kuhnBarycentricWeight_succ_zero] at hi_neg hvn hw_nonneg ⊢
        have : kuhnVertex b π j.castSucc 0 ≤ kuhnVertex b π (Fin.last n).castSucc 0 := by
          simp only [kuhnVertex_apply, Fin.val_castSucc, Fin.val_last]
          have := j.isLt; split_ifs <;> omega
        omega
      | succ i' =>
        exfalso
        cases i' using Fin.lastCases with
        | last => rw [Fin.succ_last, kuhnBarycentricWeight_succ_last] at hi_neg hvn; omega
        | cast j' => rw [kuhnBarycentricWeight_succ_succ_castSucc] at hi_neg hvn; omega
    · let q := kuhnInteriorIdx h0 hlast
      have hkq : k = q.castSucc.succ := (kuhnInteriorIdx_castSucc_succ h0 hlast).symm
      have hv' : kuhnVertex (kuhnPartner b π k).1 (kuhnPartner b π k).2 (kuhnPartnerIndex k) =
          fun r ↦ kuhnVertex b π q.castSucc.castSucc r + kuhnVertex b π q.succ.succ r -
            kuhnVertex b π q.castSucc.succ r := by
        ext r
        have hp : kuhnPartner b π k = (b, π * Equiv.swap q.castSucc q.succ) := by
          rw [hkq, kuhnPartner_castSucc_succ]
        have hp3 : kuhnPartnerIndex k = q.castSucc.succ := by
          rw [kuhnPartnerIndex, ite_eq_right_iff.mpr fun h ↦ (h0 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hlast h).elim, hkq]
        rw [hp, hp3]
        simp only [kuhnVertex_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap,
          Fin.val_castSucc, Fin.val_succ]
        by_cases h1 : π.symm r = q.castSucc
        · simp only [h1, Equiv.swap_apply_left, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
        · by_cases h2 : π.symm r = q.succ
          · simp only [h2, Equiv.swap_apply_right, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> omega
          · have : (π.symm r : ℕ) ≠ (q : ℕ) := Fin.val_ne_of_ne h1
            have : (π.symm r : ℕ) ≠ (q : ℕ) + 1 := Fin.val_ne_of_ne h2
            simp only [Equiv.swap_apply_of_ne_of_ne h1 h2]; split_ifs <;> omega
      have hext_aff : ∀ p : Fin (n + 3),
          kuhnExtendedCoord (n + 1) N
            (fun r ↦ kuhnVertex b π q.castSucc.castSucc r + kuhnVertex b π q.succ.succ r -
              kuhnVertex b π q.castSucc.succ r) p =
          kuhnExtendedCoord (n + 1) N (kuhnVertex b π q.castSucc.castSucc) p +
            kuhnExtendedCoord (n + 1) N (kuhnVertex b π q.succ.succ) p -
            kuhnExtendedCoord (n + 1) N (kuhnVertex b π q.castSucc.succ) p := fun p ↦ by
        cases p using Fin.cases with
        | zero => simp
        | succ p' =>
          cases p' using Fin.lastCases with
          | last =>
            rw [Fin.succ_last, kuhnExtendedCoord_last, kuhnExtendedCoord_last,
              kuhnExtendedCoord_last, kuhnExtendedCoord_last]; omega
          | cast r => simp
      have hw_aff : kuhnBarycentricWeight (n + 1) N
          (fun r ↦ kuhnVertex b π q.castSucc.castSucc r + kuhnVertex b π q.succ.succ r -
            kuhnVertex b π q.castSucc.succ r) i =
          kuhnBarycentricWeight (n + 1) N (kuhnVertex b π q.castSucc.castSucc) i +
            kuhnBarycentricWeight (n + 1) N (kuhnVertex b π q.succ.succ) i -
            kuhnBarycentricWeight (n + 1) N (kuhnVertex b π q.castSucc.succ) i := by
        simp only [kuhnBarycentricWeight_def, hext_aff]; omega
      rw [hv', hw_aff] at hi_neg
      cases i using Fin.cases with
      | zero =>
        exfalso
        have hv0 := (isCumulativeGridPoint_iff_forall_kuhnBarycentricWeight_nonneg.mp (hgrid 0)) 0
        simp only [kuhnBarycentricWeight_succ_zero, kuhnVertex_apply, Fin.val_castSucc,
          Fin.val_succ, Fin.val_zero] at hi_neg hv0
        split_ifs at hi_neg hv0 <;> omega
      | succ i' =>
        cases i' using Fin.lastCases with
        | last =>
          exfalso; rw [Fin.succ_last] at hi_neg
          have hvl := (isCumulativeGridPoint_iff_forall_kuhnBarycentricWeight_nonneg.mp
            (hgrid (Fin.last (n + 1)))) (Fin.last (n + 1))
          simp only [kuhnBarycentricWeight_succ_last, kuhnVertex_apply, Fin.val_castSucc,
            Fin.val_succ, Fin.val_last, (π.symm (Fin.last n)).isLt, ↓reduceIte] at hi_neg hvl
          split_ifs at hi_neg <;> omega
        | cast r =>
          simp only [kuhnBarycentricWeight_succ_succ_castSucc, kuhnVertex_apply, Fin.val_castSucc,
            Fin.val_succ] at hi_neg ⊢
          have hv0 := (isCumulativeGridPoint_iff_forall_kuhnBarycentricWeight_nonneg.mp
            (hgrid 0)) r.castSucc.succ
          simp only [kuhnBarycentricWeight_succ_succ_castSucc, kuhnVertex_apply, Fin.val_zero,
            Nat.not_lt_zero, ↓reduceIte, add_zero] at hv0
          have hva2 := (isCumulativeGridPoint_iff_forall_kuhnBarycentricWeight_nonneg.mp
            (hgrid (π.symm r.castSucc).succ)) r.castSucc.succ
          simp only [kuhnBarycentricWeight_succ_succ_castSucc, kuhnVertex_apply,
            Fin.val_succ, lt_add_one, ↓reduceIte] at hva2
          have : (π.symm r.succ : ℕ) ≠ (π.symm r.castSucc : ℕ) :=
            Fin.val_ne_of_ne (π.symm.injective.ne (Fin.castSucc_lt_succ (i := r)).ne')
          have hj_ne : (k.succAbove j : ℕ) ≠ (q : ℕ) + 1 := by
            have hne : k.succAbove j ≠ q.castSucc.succ := hkq ▸ Fin.succAbove_ne k j
            simpa [Fin.val_succ, Fin.val_castSucc] using Fin.val_ne_of_ne hne
          split_ifs at hi_neg hva2 ⊢ <;> omega

namespace PreAbstractSimplicialComplex

/-- The Freudenthal–Kuhn simplicial precomplex $\mathcal{K}_{d, N}$ on `CumulativeGridPoint d N`,
whose faces are the nonempty subsets of the $(d + 1)$-element vertex sets of all grid Kuhn
$d$-simplices at resolution $N$. -/
def kuhnComplex (d N : ℕ) : PreAbstractSimplicialComplex (CumulativeGridPoint d N) where
  faces := {τ : Finset (CumulativeGridPoint d N) | τ.Nonempty ∧
    ∃ (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (h : IsGridKuhnSimplex d N b π),
      τ ⊆ gridKuhnSimplexFinset h}
  isRelLowerSet_faces := fun {_} ⟨hτ, b, π, h, hsub⟩ ↦
    ⟨hτ, fun _ hωτ hω ↦ ⟨hω, b, π, h, hωτ.trans hsub⟩⟩

/-- Definitional equation for the face set of `PreAbstractSimplicialComplex.kuhnComplex`. -/
theorem kuhnComplex_def (d N : ℕ) :
    (kuhnComplex d N).faces = {τ : Finset (CumulativeGridPoint d N) | τ.Nonempty ∧
      ∃ (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (h : IsGridKuhnSimplex d N b π),
        τ ⊆ gridKuhnSimplexFinset h} := by rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.kuhnComplex d N`: a finite set
`τ` is a face iff it is nonempty and contained in some grid Kuhn $d$-simplex at resolution $N$. -/
@[simp, grind =] theorem mem_kuhnComplex_iff {d N : ℕ} {τ : Finset (CumulativeGridPoint d N)} :
    τ ∈ kuhnComplex d N ↔ τ.Nonempty ∧
      ∃ (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (h : IsGridKuhnSimplex d N b π),
        τ ⊆ gridKuhnSimplexFinset h := by rfl

/-- The full vertex set `gridKuhnSimplexFinset h` of any grid Kuhn $d$-simplex belongs to
`kuhnComplex d N`. -/
theorem gridKuhnSimplexFinset_mem_kuhnComplex {d N : ℕ} {b : Fin d → ℤ}
    {π : Equiv.Perm (Fin d)} (h : IsGridKuhnSimplex d N b π) :
    gridKuhnSimplexFinset h ∈ kuhnComplex d N :=
  ⟨gridKuhnSimplexFinset_nonempty h, b, π, h, Finset.Subset.rfl⟩

/-- Characterization of the $(d + 1)$-element faces ($d$-simplices) of `kuhnComplex d N`: they are
precisely the vertex sets `gridKuhnSimplexFinset h` of grid Kuhn $d$-simplices. -/
theorem mem_kuhnComplex_and_card_eq_iff {d N : ℕ} {σ : Finset (CumulativeGridPoint d N)} :
    (σ ∈ kuhnComplex d N ∧ σ.card = d + 1) ↔
      ∃ (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (h : IsGridKuhnSimplex d N b π),
        σ = gridKuhnSimplexFinset h :=
  ⟨fun ⟨⟨_, b, π, h, hsub⟩, hcard⟩ ↦
    ⟨b, π, h, Finset.eq_of_subset_of_card_le hsub (by rw [card_gridKuhnSimplexFinset, hcard])⟩,
   fun ⟨_, _, h, hσ⟩ ↦ hσ ▸ ⟨gridKuhnSimplexFinset_mem_kuhnComplex h, card_gridKuhnSimplexFinset h⟩⟩

/-- The Freudenthal–Kuhn complex $\mathcal{K}_{d, N}$ has finitely many faces. -/
theorem finite_faces_kuhnComplex (d N : ℕ) : (kuhnComplex d N).faces.Finite := Set.toFinite _

/-- The Freudenthal–Kuhn complex $\mathcal{K}_{d, N}$ is pure of dimension $d$. -/
theorem isPure_kuhnComplex (d N : ℕ) : (kuhnComplex d N).IsPure d :=
  isPure_iff.mpr fun _ ⟨_, _, _, h, hsub⟩ ↦
    ⟨gridKuhnSimplexFinset h, gridKuhnSimplexFinset_mem_kuhnComplex h, hsub,
      card_gridKuhnSimplexFinset h⟩

/-- In dimension $0$, the Freudenthal–Kuhn complex $\mathcal{K}_{0, N}$ has the unique singleton
face `{default}`. -/
theorem faces_kuhnComplex_zero_dim (N : ℕ) :
    (kuhnComplex 0 N).faces = {{(default : CumulativeGridPoint 0 N)}} := by
  ext σ; simp only [Set.mem_singleton_iff]; refine ⟨fun hσ ↦ ?_, fun h ↦ ?_⟩
  · have hle := (isPure_kuhnComplex 0 N).card_le hσ
    have hpos := Finset.card_pos.mpr (isRelLowerSet_faces _ hσ).1
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (by omega : σ.card = 1)
    exact congrArg singleton (Subsingleton.elim z default)
  · rw [h]
    exact ⟨Finset.singleton_nonempty _, 0, 1, isGridKuhnSimplex_zero_dim N 0 1,
      fun z _ ↦ mem_gridKuhnSimplexFinset_iff.mpr ⟨0, Subsingleton.elim _ z⟩⟩

private lemma erase_gridKuhnSimplexFinset_range {n N : ℕ}
    {b : Fin (n + 1) → ℤ} {π : Equiv.Perm (Fin (n + 1))}
    (h : IsGridKuhnSimplex (n + 1) N b π) (k : Fin (n + 2)) :
    Subtype.val '' (((gridKuhnSimplexFinset h).erase (gridKuhnVertex h k) :
        Finset (CumulativeGridPoint (n + 1) N)) : Set (CumulativeGridPoint (n + 1) N)) =
      Set.range (kuhnVertex b π ∘ k.succAbove) := by
  ext v; simp only [Finset.coe_erase, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
    Finset.mem_coe, mem_gridKuhnSimplexFinset_iff, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨⟨m, rfl⟩, hne⟩, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (fun hm : m = k ↦ hne (hm ▸ rfl)); exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨gridKuhnVertex h (k.succAbove j), ⟨⟨k.succAbove j, rfl⟩,
      fun heq ↦ Fin.succAbove_ne k j (gridKuhnVertex_injective h heq)⟩, rfl⟩

/-- Every `(n + 1)`-element subset `ρ` of the vertex set `gridKuhnSimplexFinset h` of a grid Kuhn
`(n + 1)`-simplex is obtained by erasing a single vertex `gridKuhnVertex h k`. -/
theorem exists_erase_of_subset_gridKuhnSimplexFinset {n N : ℕ}
    {b : Fin (n + 1) → ℤ} {π : Equiv.Perm (Fin (n + 1))}
    (h : IsGridKuhnSimplex (n + 1) N b π) {ρ : Finset (CumulativeGridPoint (n + 1) N)}
    (hsub : ρ ⊆ gridKuhnSimplexFinset h) (hcard : ρ.card = n + 1) :
    ∃ k : Fin (n + 2), ρ = (gridKuhnSimplexFinset h).erase (gridKuhnVertex h k) := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, card_gridKuhnSimplexFinset, hcard]; omega :
      (gridKuhnSimplexFinset h \ ρ).card = 1)
  obtain ⟨hzS, hzρ⟩ := Finset.mem_sdiff.mp (hz.symm ▸ Finset.mem_singleton_self z)
  obtain ⟨k, rfl⟩ := mem_gridKuhnSimplexFinset_iff.mp hzS
  refine ⟨k, Finset.eq_of_subset_of_card_le
    (fun w hw ↦ Finset.mem_erase.mpr ⟨fun hwk ↦ hzρ (hwk ▸ hw), hsub hw⟩) ?_⟩
  rw [Finset.card_erase_of_mem hzS, card_gridKuhnSimplexFinset, hcard]; omega

/-- Any `(n + 1)`-facet of `kuhnComplex (n + 1) N` incident to the `k₁`-th ridge of a grid Kuhn
`(n + 1)`-simplex `(b₁, π₁)` is either `(b₁, π₁)` itself or its partner simplex
`kuhnPartner b₁ π₁ k₁`. -/
theorem incidentFacets_erase_subset_or_eq {n N : ℕ}
    {b₁ : Fin (n + 1) → ℤ} {π₁ : Equiv.Perm (Fin (n + 1))}
    (hgrid₁ : IsGridKuhnSimplex (n + 1) N b₁ π₁) (k₁ : Fin (n + 2))
    {ρ : Finset (CumulativeGridPoint (n + 1) N)} (hρcard : ρ.card = n + 1)
    (hρ_eq : ρ = (gridKuhnSimplexFinset hgrid₁).erase (gridKuhnVertex hgrid₁ k₁))
    {σ₂ : Finset (CumulativeGridPoint (n + 1) N)}
    (hσ₂ : σ₂ ∈ (kuhnComplex (n + 1) N).incidentFacets (n + 1) ρ) :
    σ₂ = gridKuhnSimplexFinset hgrid₁ ∨
      ∃ hp : IsGridKuhnSimplex (n + 1) N (kuhnPartner b₁ π₁ k₁).1 (kuhnPartner b₁ π₁ k₁).2,
        σ₂ = gridKuhnSimplexFinset hp := by
  rw [mem_incidentFacets_iff] at hσ₂
  obtain ⟨b₂, π₂, hgrid₂, rfl⟩ := mem_kuhnComplex_and_card_eq_iff.mp ⟨hσ₂.1, hσ₂.2.2⟩
  obtain ⟨k₂, hρ_eq₂⟩ := exists_erase_of_subset_gridKuhnSimplexFinset hgrid₂ hσ₂.2.1 hρcard
  have hrange : Set.range (kuhnVertex b₁ π₁ ∘ k₁.succAbove) =
      Set.range (kuhnVertex b₂ π₂ ∘ k₂.succAbove) := by
    rw [← erase_gridKuhnSimplexFinset_range hgrid₁ k₁,
      ← erase_gridKuhnSimplexFinset_range hgrid₂ k₂, ← hρ_eq, ← hρ_eq₂]
  rcases kuhnRidge_eq_classification hrange with ⟨rfl, rfl⟩ | ⟨hb₂, hπ₂⟩
  · exact Or.inl rfl
  · subst hb₂; subst hπ₂; exact Or.inr ⟨hgrid₂, rfl⟩

/-- The Freudenthal–Kuhn complex $\mathcal{K}_{d, N}$ is a weak $d$-pseudomanifold for all
$d, N \in \mathbb{N}$. -/
theorem isWeakPseudomanifold_kuhnComplex (d N : ℕ) :
    (kuhnComplex d N).IsWeakPseudomanifold d := by
  rw [isWeakPseudomanifold_iff_ncard_of_finite (finite_faces_kuhnComplex d N)]
  refine ⟨isPure_kuhnComplex d N, fun ρ hρ ↦ ?_⟩
  cases d with
  | zero => exact (not_isRidge_zero _ ρ hρ).elim
  | succ n =>
    obtain ⟨hρK, hρcard⟩ := isRidge_iff.mp hρ
    obtain ⟨σ₁, hσ₁, hρσ₁, hcard₁⟩ := (isPure_kuhnComplex (n + 1) N).exists_coface hρK
    obtain ⟨b₁, π₁, hgrid₁, rfl⟩ := mem_kuhnComplex_and_card_eq_iff.mp ⟨hσ₁, hcard₁⟩
    obtain ⟨k₁, hρ_eq⟩ := exists_erase_of_subset_gridKuhnSimplexFinset hgrid₁ hρσ₁ hρcard
    by_cases hp : IsGridKuhnSimplex (n + 1) N (kuhnPartner b₁ π₁ k₁).1 (kuhnPartner b₁ π₁ k₁).2
    · have hsub : (kuhnComplex (n + 1) N).incidentFacets (n + 1) ρ ⊆
          {gridKuhnSimplexFinset hgrid₁, gridKuhnSimplexFinset hp} := fun σ₂ hσ₂ ↦ by
        rcases incidentFacets_erase_subset_or_eq hgrid₁ k₁ hρcard hρ_eq hσ₂ with rfl | ⟨_, rfl⟩
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl
      exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans (by simp))
    · have hsub : (kuhnComplex (n + 1) N).incidentFacets (n + 1) ρ ⊆
          {gridKuhnSimplexFinset hgrid₁} := fun σ₂ hσ₂ ↦ by
        rcases incidentFacets_erase_subset_or_eq hgrid₁ k₁ hρcard hρ_eq hσ₂ with rfl | ⟨hp', _⟩
        · exact Set.mem_singleton _
        · exact (hp hp').elim
      exact (Set.ncard_le_ncard hsub).trans (by simp)

/-- Every boundary $(n + 1)$-ridge $\rho$ of $\mathcal{K}_{n + 1, N}$ lies in some coordinate
hyperplane $\{z \in V_{n + 1, N} \mid w_N(z)(i) = 0\}$ ($i \in \mathrm{Fin}(n + 2)$). -/
theorem exists_weight_eq_zero_of_isBoundaryRidge_kuhnComplex {n N : ℕ}
    {ρ : Finset (CumulativeGridPoint (n + 1) N)}
    (hb : (kuhnComplex (n + 1) N).IsBoundaryRidge (n + 1) ρ) :
    ∃ i : Fin (n + 2), ∀ z ∈ ρ, kuhnBarycentricWeight (n + 1) N z.val i = 0 := by
  obtain ⟨hρ, huniq_card⟩ := (isBoundaryRidge_iff_ncard_of_finite
    (finite_faces_kuhnComplex (n + 1) N)).mp hb
  obtain ⟨hρK, hρcard⟩ := isRidge_iff.mp hρ
  obtain ⟨σ₁, hσ₁, hρσ₁, hcard₁⟩ := (isPure_kuhnComplex (n + 1) N).exists_coface hρK
  obtain ⟨b₁, π₁, hgrid₁, rfl⟩ := mem_kuhnComplex_and_card_eq_iff.mp ⟨hσ₁, hcard₁⟩
  obtain ⟨k₁, hρ_eq⟩ := exists_erase_of_subset_gridKuhnSimplexFinset hgrid₁ hρσ₁ hρcard
  have hnot_partner : ¬ IsGridKuhnSimplex (n + 1) N
      (kuhnPartner b₁ π₁ k₁).1 (kuhnPartner b₁ π₁ k₁).2 := by
    intro hp
    have hρ_sub_p : ρ ⊆ gridKuhnSimplexFinset hp := fun z hz ↦ by
      rw [hρ_eq] at hz
      obtain ⟨hz_ne, hz_mem⟩ := Finset.mem_erase.mp hz
      obtain ⟨k, rfl⟩ := mem_gridKuhnSimplexFinset_iff.mp hz_mem
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (fun h : k = k₁ ↦ hz_ne (h ▸ rfl))
      exact mem_gridKuhnSimplexFinset_iff.mpr
        ⟨(kuhnPartnerIndex k₁).succAbove j,
          Subtype.ext (kuhnVertex_kuhnPartner_succAbove b₁ π₁ k₁ j)⟩
    have hne_facets : gridKuhnSimplexFinset hgrid₁ ≠ gridKuhnSimplexFinset hp := fun heq ↦ by
      obtain ⟨hb_eq, hπ_eq⟩ := (gridKuhnSimplexFinset_eq_iff hgrid₁ hp).mp heq
      exact kuhnPartner_ne_self b₁ π₁ k₁ (Prod.ext hb_eq.symm hπ_eq.symm)
    have hpair : ({gridKuhnSimplexFinset hgrid₁, gridKuhnSimplexFinset hp} :
        Set (Finset (CumulativeGridPoint (n + 1) N))) ⊆
        (kuhnComplex (n + 1) N).incidentFacets (n + 1) ρ := by
      rintro τ (rfl | rfl) <;> rw [mem_incidentFacets_iff]
      · exact ⟨gridKuhnSimplexFinset_mem_kuhnComplex hgrid₁, hρσ₁, card_gridKuhnSimplexFinset _⟩
      · exact ⟨gridKuhnSimplexFinset_mem_kuhnComplex hp, hρ_sub_p, card_gridKuhnSimplexFinset _⟩
    have hle := Set.ncard_le_ncard hpair
      (finite_incidentFacets_of_finite_faces (finite_faces_kuhnComplex (n + 1) N) (n + 1) ρ)
    rw [Set.ncard_pair hne_facets, huniq_card] at hle; omega
  obtain ⟨i, hi⟩ := not_isGridKuhnSimplex_kuhnPartner_imp hgrid₁ k₁ hnot_partner
  refine ⟨i, fun z hz ↦ ?_⟩
  rw [hρ_eq] at hz
  obtain ⟨hz_ne, hz_mem⟩ := Finset.mem_erase.mp hz
  obtain ⟨k, rfl⟩ := mem_gridKuhnSimplexFinset_iff.mp hz_mem
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (fun h : k = k₁ ↦ hz_ne (h ▸ rfl))
  exact hi j

end PreAbstractSimplicialComplex

end KuhnPseudomanifoldAndBoundary
