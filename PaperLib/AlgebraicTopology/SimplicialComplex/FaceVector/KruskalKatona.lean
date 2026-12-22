module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayCascade
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic

/-!
# Kruskal--Katona Theory for Simplicial Face Vectors and `f`-Polynomials

Enumerative theory characterizing the face vectors and rank-`d` `f`-polynomials
of finite abstract simplicial complexes via colexicographic initial segments and Macaulay cascades:

1. **Canonical colexicographic initial segments (`PaperLib.Finset.Colex.initSegCard`)**:
   totalized construction of the unique colexicographic initial segment of `d`-subsets of `Fin N`
   of cardinality `c` (when `c ≤ N.choose d`), shadow monotonicity, and the binomial cascade bound
   `c i ≤ (c 1).choose i`.
2. **Zero-vertex filter splits**:
   exact formulas for the number of sets in a colexicographic initial segment omitting or containing
   `0 : Fin N` in terms of `Nat.macaulayCascade`.
3. **Kruskal--Katona characterization of simplicial `f`-polynomials**:
   the shadow inequality `Nat.macaulayShadow i (K.augFaceCount i) ≤ K.augFaceCount (i - 1)`,
   the canonical colex complex `PaperLib.AbstractSimplicialComplex.colexComplex`, exact
   biconditional characterization `PaperLib.AbstractSimplicialComplex.kruskalKatona_fPolynomial_iff`
   (and positive-vertex form
   `PaperLib.AbstractSimplicialComplex.kruskalKatona_fPolynomial_iff_of_pos`), and `[Nontrivial]`
   realizability witnesses (`1 + 4 X + 4 X^2` versus `1 + 2 X + 2 X^2`).

## Main declarations

- `PaperLib.Finset.Colex.initSegCard`, `PaperLib.Finset.Colex.initSegCard_def`,
  `PaperLib.Finset.Colex.initSegCard_zero_right`, `PaperLib.Finset.Colex.isInitSeg_initSegCard`,
  `PaperLib.Finset.Colex.card_initSegCard`, `PaperLib.Finset.Colex.card_shadow_initSegCard`,
  `PaperLib.Finset.Colex.eq_initSegCard_of_isInitSeg`, `PaperLib.Finset.Colex.initSegCard_mono`,
  `PaperLib.Finset.Colex.shadow_initSegCard_eq`,
  `PaperLib.Finset.Colex.shadow_initSegCard_subset_of_le`,
  `PaperLib.Finset.Colex.le_choose_of_forall_macaulayShadow_le`.
- `PaperLib.Finset.Colex.card_filter_zero_notMem_of_isInitSeg`,
  `PaperLib.Finset.Colex.card_filter_zero_mem_of_isInitSeg`,
  `PaperLib.Finset.Colex.card_filter_zero_notMem_initSegCard`,
  `PaperLib.Finset.Colex.card_filter_zero_mem_initSegCard`.
- `PaperLib.PreAbstractSimplicialComplex.macaulayShadow_augFaceCount_le`,
  `PaperLib.AbstractSimplicialComplex.macaulayShadow_augFaceCount_le`.
- `PaperLib.AbstractSimplicialComplex.colexComplex`,
  `PaperLib.AbstractSimplicialComplex.mem_colexComplex_iff`,
  `PaperLib.AbstractSimplicialComplex.card_le_of_mem_colexComplex`,
  `PaperLib.AbstractSimplicialComplex.finite_faces_colexComplex`,
  `PaperLib.AbstractSimplicialComplex.augFaceCount_colexComplex_eq`,
  `PaperLib.AbstractSimplicialComplex.fPolynomial_colexComplex`,
  `PaperLib.AbstractSimplicialComplex.dimension_colexComplex_le`,
  `PaperLib.AbstractSimplicialComplex.card_filter_zero_notMem_colexComplex`,
  `PaperLib.AbstractSimplicialComplex.card_filter_zero_mem_colexComplex`.
- `PaperLib.AbstractSimplicialComplex.kruskalKatona_fPolynomial_iff`,
  `PaperLib.AbstractSimplicialComplex.kruskalKatona_fPolynomial_iff_of_pos`,
  `PaperLib.AbstractSimplicialComplex.exists_fPolynomial_one_add_four_X_add_four_X_sq`,
  `PaperLib.AbstractSimplicialComplex.not_exists_fPolynomial_one_add_two_X_add_two_X_sq`.

## References

* Feihu Liu, Ying Wang, Zihao Zhang, *Counterexamples to the Mu--Welker recursive decomposition
  in every degree*, arXiv:2609.23694 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped FinsetFamily

namespace PaperLib.Finset.Colex

open _root_.Finset.Colex

/-! ### 1. Canonical colexicographic initial segments and cascade binomial bounds -/

/-- Canonical colexicographic initial segment of `d`-subsets of `Fin N` of cardinality `c`
(taking `{∅}` when `d = 0` and `c = 1`, and `∅` when `N.choose d < c`). -/
noncomputable def initSegCard (N d c : ℕ) : Finset (Finset (Fin N)) :=
  if h : c ≤ N.choose d then
    if hd : 1 ≤ d then
      (Finset.exists_isInitSeg_card_shadow_eq_macaulayShadow hd h).choose
    else if c = 0 then ∅ else {∅}
  else ∅

/-- Definitional expansion of `PaperLib.Finset.Colex.initSegCard`. -/
theorem initSegCard_def (N d c : ℕ) :
    initSegCard N d c =
      if h : c ≤ N.choose d then
        if hd : 1 ≤ d then
          (Finset.exists_isInitSeg_card_shadow_eq_macaulayShadow hd h).choose
        else if c = 0 then ∅ else {∅}
      else ∅ := by rfl

/-- The canonical colexicographic initial segment of cardinality `0` is empty. -/
@[simp, grind =]
theorem initSegCard_zero_right (N d : ℕ) : initSegCard N d 0 = ∅ := by
  rw [initSegCard_def, dite_eq_left (Nat.zero_le _)]
  by_cases hd : 1 ≤ d
  · rw [dite_eq_left hd]
    have hspec :=
      (Finset.exists_isInitSeg_card_shadow_eq_macaulayShadow (N := N) hd
        (Nat.zero_le _)).choose_spec
    exact Finset.card_eq_zero.mp hspec.2.1
  · rw [dite_eq_right hd, ite_eq_left rfl]

/-- Every `initSegCard N d c` is a colexicographic initial segment of `d`-subsets of `Fin N`. -/
theorem isInitSeg_initSegCard (N d c : ℕ) : IsInitSeg (initSegCard N d c) d := by
  rw [initSegCard_def]
  split_ifs with hc hd hc0
  · exact (Finset.exists_isInitSeg_card_shadow_eq_macaulayShadow hd hc).choose_spec.1
  · exact isInitSeg_empty
  · have hd0 : d = 0 := by omega
    subst hd0
    refine ⟨fun σ hσ ↦ ?_, fun s t hs ⟨hts, ht⟩ ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_singleton] at hσ
      simp [hσ]
    · rw [Finset.mem_singleton] at hs
      subst hs
      have hte : t = ∅ := Finset.card_eq_zero.mp ht
      subst hte
      exact absurd hts (lt_irrefl _)
  · exact isInitSeg_empty

/-- For `c ≤ N.choose d`, `initSegCard N d c` has cardinality `c`. -/
theorem card_initSegCard {N d c : ℕ} (hc : c ≤ N.choose d) :
    (initSegCard N d c).card = c := by
  rw [initSegCard_def, dite_eq_left hc]
  split_ifs with hd hc0
  · exact (Finset.exists_isInitSeg_card_shadow_eq_macaulayShadow hd hc).choose_spec.2.1
  · simp [hc0]
  · have hd0 : d = 0 := by omega
    rw [hd0, Nat.choose_zero_right] at hc
    have hc1 : c = 1 := by omega
    simp [hc1]

/-- For `c ≤ N.choose d`, the lower shadow of `initSegCard N d c` has cardinality
`Nat.macaulayShadow d c`. -/
theorem card_shadow_initSegCard {N d c : ℕ} (hc : c ≤ N.choose d) :
    (∂ (initSegCard N d c)).card = Nat.macaulayShadow d c := by
  rw [initSegCard_def, dite_eq_left hc]
  split_ifs with hd hc0
  · exact (Finset.exists_isInitSeg_card_shadow_eq_macaulayShadow hd hc).choose_spec.2.2
  · have hd0 : d = 0 := by omega
    subst hd0; simp
  · have hd0 : d = 0 := by omega
    subst hd0; simp

/-- Uniqueness of colexicographic initial segments: any `d`-uniform initial segment `𝒞` of
cardinality `c` on `Fin N` equals `initSegCard N d c`. -/
theorem eq_initSegCard_of_isInitSeg {N d c : ℕ} {𝒞 : Finset (Finset (Fin N))}
    (h𝒞 : IsInitSeg 𝒞 d) (hc : 𝒞.card = c) : 𝒞 = initSegCard N d c := by
  have hsub : 𝒞 ⊆ Finset.univ.powersetCard d := fun σ hσ ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h𝒞.1 hσ⟩
  have hle : c ≤ N.choose d := by
    simpa [hc, Finset.card_powersetCard, Finset.card_fin] using Finset.card_le_card hsub
  have hinit : IsInitSeg (initSegCard N d c) d := isInitSeg_initSegCard N d c
  have hcard : (initSegCard N d c).card = c := card_initSegCard hle
  rcases h𝒞.total hinit with h1 | h2
  · exact Finset.eq_of_subset_of_card_le h1 (by omega)
  · exact (Finset.eq_of_subset_of_card_le h2 (by omega)).symm

/-- Monotonicity of `initSegCard N d`: for `c₁ ≤ c₂ ≤ N.choose d`,
`initSegCard N d c₁ ⊆ initSegCard N d c₂`. -/
theorem initSegCard_mono {N d c₁ c₂ : ℕ} (h₁₂ : c₁ ≤ c₂) (h₂ : c₂ ≤ N.choose d) :
    initSegCard N d c₁ ⊆ initSegCard N d c₂ := by
  have h₁ : c₁ ≤ N.choose d := h₁₂.trans h₂
  rcases (isInitSeg_initSegCard N d c₁).total (isInitSeg_initSegCard N d c₂) with hsub | hsub
  · exact hsub
  · have hcard : (initSegCard N d c₂).card ≤ (initSegCard N d c₁).card :=
      Finset.card_le_card hsub
    rw [card_initSegCard h₁, card_initSegCard h₂] at hcard
    have heq : c₁ = c₂ := le_antisymm h₁₂ hcard
    rw [heq]

/-- The lower shadow of `initSegCard N d c` is `initSegCard N (d - 1) (Nat.macaulayShadow d c)`. -/
theorem shadow_initSegCard_eq {N d c : ℕ} (hc : c ≤ N.choose d) :
    ∂ (initSegCard N d c) = initSegCard N (d - 1) (Nat.macaulayShadow d c) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.zero_sub, Nat.macaulayShadow_zero_left, initSegCard_zero_right]
    rw [initSegCard_def, dite_eq_left hc, dite_eq_right (by omega)]
    split_ifs <;> simp
  · exact eq_initSegCard_of_isInitSeg (isInitSeg_initSegCard N d c).shadow
      (card_shadow_initSegCard hc)

/-- Shadow inclusion from the Kruskal--Katona numerical bound: whenever `c ≤ N.choose d`,
`b ≤ N.choose (d - 1)`, and `Nat.macaulayShadow d c ≤ b`, we have
`∂ (initSegCard N d c) ⊆ initSegCard N (d - 1) b`. -/
theorem shadow_initSegCard_subset_of_le {N d b c : ℕ} (hc : c ≤ N.choose d)
    (hb : b ≤ N.choose (d - 1)) (hsh : Nat.macaulayShadow d c ≤ b) :
    ∂ (initSegCard N d c) ⊆ initSegCard N (d - 1) b := by
  rw [shadow_initSegCard_eq hc]
  exact initSegCard_mono hsh hb

private lemma le_choose_succ_of_macaulayShadow_le {i m x : ℕ} (hi : 1 ≤ i)
    (hsh : Nat.macaulayShadow (i + 1) x ≤ m.choose i) : x ≤ m.choose (i + 1) := by
  by_contra! hgt
  have hx : m.choose (i + 1) + 1 ≤ x := hgt
  have hsh_le : Nat.macaulayShadow (i + 1) (m.choose (i + 1) + 1) ≤ m.choose i :=
    (Nat.macaulayShadow_mono (i + 1) hx).trans hsh
  rcases le_or_gt m i with hmi | him
  · have hm0 : m.choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hm0, zero_add] at hsh_le
    have h1 : Nat.macaulayShadow (i + 1) 1 = i + 1 := by
      have hself : Nat.macaulayShadow (i + 1) ((i + 1).choose (i + 1)) = (i + 1).choose i :=
        Nat.macaulayShadow_choose (by omega) le_rfl
      simpa using hself
    rw [h1] at hsh_le
    have hle1 : m.choose i ≤ 1 := by
      rcases eq_or_lt_of_le hmi with rfl | hlt
      · simp
      · rw [Nat.choose_eq_zero_of_lt hlt]; exact Nat.zero_le _
    omega
  · have hlt_ch : 1 < m.choose i := by
      have h1 : i + 1 ≤ m.choose i := by simpa using Nat.choose_le_choose i him
      omega
    have hadd := Nat.macaulayShadow_choose_add (d := i) (m := m) (r := 1) hi him hlt_ch
    have hsh1 : 1 ≤ Nat.macaulayShadow i 1 := by
      have hself : Nat.macaulayShadow i (i.choose i) = i.choose (i - 1) :=
        Nat.macaulayShadow_choose hi le_rfl
      rw [Nat.choose_self] at hself
      rw [hself]
      exact Nat.choose_pos (by omega)
    omega

/-- Cascade binomial bound: if `1 ≤ d` and `c : ℕ → ℕ` satisfies the Kruskal--Katona shadow
inequalities `Nat.macaulayShadow i (c i) ≤ c (i - 1)` for `i ∈ Finset.Icc 2 d`, then
`c i ≤ (c 1).choose i` for all `i ∈ Finset.Icc 1 d`. -/
theorem le_choose_of_forall_macaulayShadow_le (c : ℕ → ℕ) {d : ℕ} (hd : 1 ≤ d)
    (hkk : ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (c i) ≤ c (i - 1)) :
    ∀ i ∈ Finset.Icc 1 d, c i ≤ (c 1).choose i := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro i hi
    have hi1 : i = 1 := by have := Finset.mem_Icc.mp hi; omega
    subst hi1; simp
  | succ k hk ih =>
    have ih' := ih fun i hi ↦ hkk i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ k)⟩)
    intro i hi
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    rcases le_or_gt i k with hle | hgt
    · exact ih' i (Finset.mem_Icc.mpr ⟨hi1, hle⟩)
    · have hik1 : i = k + 1 := by omega
      subst hik1
      have hmem : k + 1 ∈ Finset.Icc 2 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
      have hstep := (hkk (k + 1) hmem).trans (by simpa using ih' k hk_mem)
      exact le_choose_succ_of_macaulayShadow_le hk hstep

/-! ### 2. Zero-vertex filter split for colexicographic initial segments -/

private lemma card_filter_val_lt {N m : ℕ} (hmn : m ≤ N) :
    ({x : Fin N | x.val < m} : Finset (Fin N)).card = m := by
  have hbij : ({x : Fin N | x.val < m} : Finset (Fin N)) =
      (Finset.univ : Finset (Fin m)).map
        ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩,
          fun _ _ h ↦ by ext; simpa using congrArg Fin.val h⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma isInitSeg_powersetCard_val_lt (N m d : ℕ) :
    IsInitSeg (Finset.powersetCard d ({x : Fin N | x.val < m} : Finset (Fin N))) d := by
  refine ⟨Set.sized_powersetCard _ _, fun s u hs ⟨hus, hucard⟩ ↦ ?_⟩
  rw [Finset.mem_powersetCard] at hs ⊢
  refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hucard⟩
  by_cases hmN : m < N
  · let xm : Fin N := ⟨m, hmN⟩
    have hlt := forall_lt_mono (a := xm) hus.le
      (fun y hy ↦ Fin.lt_def.mpr (Finset.mem_filter.mp (hs.1 hy)).2) x hx
    exact Fin.lt_def.mp hlt
  · exact lt_of_lt_of_le x.isLt (not_lt.mp hmN)

private lemma isInitSeg_union_lift_fin {N m d : ℕ} (hm_lt_N : m < N)
    {𝒞' : Finset (Finset (Fin m))} (h𝒞'_init : IsInitSeg 𝒞' (d + 1)) :
    let emb : Fin m ↪ Fin N :=
      ⟨fun i ↦ ⟨i.val, lt_trans i.isLt hm_lt_N⟩,
        fun _ _ h ↦ by ext; simpa using congrArg Fin.val h⟩
    let xm : Fin N := ⟨m, hm_lt_N⟩
    have hxm_not : ∀ t : Finset (Fin m), xm ∉ t.map emb := fun t ↦ by
      simp only [Finset.mem_map, emb, xm, Fin.ext_iff]
      rintro ⟨i, _, hi⟩
      exact i.isLt.ne hi
    let liftMap : Finset (Fin m) ↪ Finset (Fin N) :=
      ⟨fun t ↦ insert xm (t.map emb), fun t₁ t₂ h ↦ Finset.map_injective emb (by
        simpa [Finset.erase_insert (hxm_not t₁), Finset.erase_insert (hxm_not t₂)] using
          congrArg (fun s ↦ s.erase xm) h)⟩
    IsInitSeg
      (Finset.powersetCard (d + 2) ({x : Fin N | x.val < m} : Finset (Fin N)) ∪ 𝒞'.map liftMap)
      (d + 2) := by
  intro emb xm hxm_not liftMap
  refine ⟨fun s hs ↦ ?_, fun s u hs ⟨hus, hucard⟩ ↦ ?_⟩
  · rcases Finset.mem_union.mp hs with hs₀ | hs₁
    · exact (Finset.mem_powersetCard.mp hs₀).2
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs₁
      change (insert xm (t.map emb)).card = d + 2
      rw [Finset.card_insert_of_notMem (hxm_not t), Finset.card_map, h𝒞'_init.1 ht]
  · by_cases hlt_m : ∀ x ∈ u, x.val < m
    · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_m x hx⟩, hucard⟩)
    · push Not at hlt_m
      obtain ⟨x₀, hx₀u, hx₀ge⟩ := hlt_m
      have hs₁ := (Finset.mem_union.mp hs).resolve_left fun hs₀ ↦ by
        exact hx₀ge.not_gt (Fin.lt_def.mp (forall_lt_mono (a := xm) hus.le
          (fun y hy ↦ Fin.lt_def.mpr (Finset.mem_filter.mp
            ((Finset.mem_powersetCard.mp hs₀).1 hy)).2) x₀ hx₀u))
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs₁
      have hle_m : ∀ x ∈ u, x ≤ xm := forall_le_mono hus.le fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact le_rfl
        · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz'; exact Fin.le_def.mpr i.isLt.le
      have hxmu : xm ∈ u := le_antisymm (hle_m x₀ hx₀u) (Fin.le_def.mpr hx₀ge) ▸ hx₀u
      let u' : Finset (Fin m) := {i : Fin m | emb i ∈ u.erase xm}
      have hu_eq : u = insert xm (u'.map emb) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_map, u', Finset.mem_filter, Finset.mem_univ,
          true_and, emb]
        refine ⟨fun hzu ↦ ?_, fun h ↦ h.elim (fun hzx ↦ hzx ▸ hxmu)
          fun ⟨_, hi, hzeq⟩ ↦ hzeq ▸ Finset.mem_of_mem_erase hi⟩
        by_cases hzx : z = xm
        · exact Or.inl hzx
        · have hzle : z.val ≤ m := Fin.le_def.mp (hle_m z hzu)
          have hzne : z.val ≠ m := fun h ↦ hzx (Fin.ext h)
          exact Or.inr ⟨⟨z.val, by omega⟩, Finset.mem_erase.mpr ⟨hzx, hzu⟩, by ext; rfl⟩
      have hu'_card : u'.card = d + 1 := by
        rw [hu_eq, Finset.card_insert_of_notMem (hxm_not u'), Finset.card_map] at hucard
        omega
      have hsdiff : ∀ v : Finset (Fin m), insert xm (v.map emb) \ {xm} = v.map emb := fun v ↦ by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hy, hne⟩ ↦ hy.resolve_left hne,
          fun hy ↦ ⟨Or.inr hy, fun h ↦ hxm_not v (h ▸ hy)⟩⟩
      have hus' : toColex (u'.map emb) < toColex (t.map emb) := by
        rw [hu_eq] at hus
        change toColex (insert xm (u'.map emb)) < toColex (insert xm (t.map emb)) at hus
        rwa [← hsdiff u', ← hsdiff t, toColex_sdiff_lt_toColex_sdiff
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))]
      have hemb_mono : StrictMono emb := fun _ _ hij ↦ hij
      have hu'_lt : toColex u' < toColex t := by
        simpa [Finset.map_eq_image, toColex_image_lt_toColex_image hemb_mono] using hus'
      exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨u', h𝒞'_init.2 ht ⟨hu'_lt, hu'_card⟩, hu_eq.symm⟩)

private lemma sum_split_cascade_choose {i c : ℕ} (hi : 1 ≤ i) :
    (∑ k : Fin i, if k.val + 1 ≤ Nat.macaulayCascade i c k then
        (Nat.macaulayCascade i c k - 1).choose (k.val + 1) else 0) +
      (∑ k : Fin i, if k.val + 1 ≤ Nat.macaulayCascade i c k then
        (Nat.macaulayCascade i c k - 1).choose k.val else 0) = c := by
  rw [← Finset.sum_add_distrib]
  calc ∑ k : Fin i, ((if k.val + 1 ≤ Nat.macaulayCascade i c k then
          (Nat.macaulayCascade i c k - 1).choose (k.val + 1) else 0) +
        (if k.val + 1 ≤ Nat.macaulayCascade i c k then
          (Nat.macaulayCascade i c k - 1).choose k.val else 0))
      = ∑ k : Fin i, (Nat.macaulayCascade i c k).choose (k.val + 1) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with h
          · have h1 : 1 ≤ Nat.macaulayCascade i c k := by omega
            conv_rhs => rw [show Nat.macaulayCascade i c k =
              (Nat.macaulayCascade i c k - 1) + 1 by omega, Nat.choose_succ_succ]
            ring
          · symm; exact Nat.choose_eq_zero_of_lt (by omega)
    _ = Nat.macaulayBinomVal i (Nat.macaulayCascade i c) :=
          (Nat.macaulayBinomVal_def i (Nat.macaulayCascade i c)).symm
    _ = c := Nat.macaulayBinomVal_macaulayCascade hi c

/-- Zero-exclusion count on a colexicographic initial segment: for `N > 0`, `1 ≤ i`, and any
`i`-uniform colexicographic initial segment `𝒞` of cardinality `c` on `Fin N`, the number of sets
in `𝒞` not containing `0 : Fin N` equals
`∑ k : Fin i, if k.val + 1 ≤ Nat.macaulayCascade i c k then
(Nat.macaulayCascade i c k - 1).choose (k.val + 1) else 0`. -/
theorem card_filter_zero_notMem_of_isInitSeg {N i c : ℕ} [NeZero N] (hi : 1 ≤ i)
    {𝒞 : Finset (Finset (Fin N))} (h𝒞 : IsInitSeg 𝒞 i) (hc : 𝒞.card = c) :
    (𝒞.filter fun σ ↦ (0 : Fin N) ∉ σ).card =
      ∑ k : Fin i, if k.val + 1 ≤ Nat.macaulayCascade i c k then
        (Nat.macaulayCascade i c k - 1).choose (k.val + 1) else 0 := by
  induction i generalizing N c with
  | zero => omega
  | succ i' ih =>
    have hc_le : c ≤ N.choose (i' + 1) := by
      have hsub : 𝒞 ⊆ Finset.univ.powersetCard (i' + 1) := fun σ hσ ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h𝒞.1 hσ⟩
      simpa [hc, Finset.card_powersetCard, Finset.card_fin] using Finset.card_le_card hsub
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · have h𝒞0 : 𝒞 = ∅ := Finset.card_eq_zero.mp hc
      simp [h𝒞0]
    rcases i' with _ | i''
    · have hcN : c ≤ N := by simpa using hc_le
      let S : Finset (Fin N) := {x : Fin N | x.val < c}
      let 𝒞₀ : Finset (Finset (Fin N)) := Finset.powersetCard 1 S
      have hcardS : S.card = c := card_filter_val_lt hcN
      have h𝒞₀_init : IsInitSeg 𝒞₀ 1 := isInitSeg_powersetCard_val_lt N c 1
      have h𝒞₀_card : 𝒞₀.card = c := by rw [Finset.card_powersetCard, hcardS, Nat.choose_one_right]
      have h𝒞eq : 𝒞 = 𝒞₀ := by
        rcases h𝒞.total h𝒞₀_init with h1 | h2
        · exact Finset.eq_of_subset_of_card_le h1 (by omega)
        · exact (Finset.eq_of_subset_of_card_le h2 (by omega)).symm
      have hfilt : 𝒞₀.filter (fun σ ↦ (0 : Fin N) ∉ σ) = Finset.powersetCard 1 (S.erase 0) := by
        ext σ
        simp only [Finset.mem_filter, 𝒞₀, Finset.mem_powersetCard, Finset.subset_erase]
        tauto
      have h0S : (0 : Fin N) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hc_pos⟩
      rw [h𝒞eq, hfilt, Finset.card_powersetCard, Finset.card_erase_of_mem h0S, hcardS,
        Nat.choose_one_right]
      rw [show (0 : ℕ) + 1 = 1 from rfl, Fin.sum_univ_one]
      simp only [Fin.val_zero, zero_add, Nat.macaulayCascade_one]
      rw [ite_eq_left (Nat.succ_le_of_lt hc_pos), Nat.choose_one_right]
    · rcases eq_or_lt_of_le hc_le with rfl | hc_lt
      · have hdN : i'' + 2 ≤ N := by
          by_contra! hgt
          have h0 : N.choose (i'' + 2) = 0 := Nat.choose_eq_zero_of_lt hgt
          rw [show i'' + 1 + 1 = i'' + 2 by omega] at hc_pos
          omega
        have h𝒞eq : 𝒞 = Finset.univ.powersetCard (i'' + 2) := by
          refine Finset.eq_of_subset_of_card_le (fun σ hσ ↦
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h𝒞.1 hσ⟩) ?_
          rw [hc, Finset.card_powersetCard, Finset.card_fin]
        have hfilt : (Finset.univ.powersetCard (i'' + 2)).filter (fun σ ↦ (0 : Fin N) ∉ σ) =
            Finset.powersetCard (i'' + 2) (Finset.univ.erase (0 : Fin N)) := by
          ext σ; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]; tauto
        rw [h𝒞eq, hfilt, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin]
        have hcas : Nat.macaulayCascade (i'' + 2) (N.choose (i'' + 2)) =
            Fin.snoc (α := fun _ ↦ ℕ) (Nat.macaulayCascade (i'' + 1) 0) N := by
          simpa using Nat.macaulayCascade_choose_add (d := i'' + 1) (m := N) (r := 0)
            (by omega) hdN (Nat.choose_pos (by omega))
        rw [hcas, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.val_castSucc, Nat.macaulayCascade_zero_right,
          Fin.snoc_last, Fin.val_last]
        have hsum0 : ∑ k : Fin (i'' + 1), (if k.val + 1 ≤ k.val then
            (k.val - 1).choose (k.val + 1) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
        rw [hsum0, zero_add, ite_eq_left (by omega)]
      · rw [show i'' + 1 + 1 = i'' + 2 by omega] at hc_lt
        obtain ⟨hdm, hm_le, hm_lt_succ⟩ := Nat.findGreatest_choose_spec i'' (by omega : c ≠ 0)
        set m := Nat.findGreatest (fun k ↦ k.choose (i'' + 2) ≤ c) (c + i'' + 2)
        have hm_lt_N : m < N := by
          by_contra! hge
          have := Nat.choose_le_choose (i'' + 2) hge
          omega
        set r := c - m.choose (i'' + 2)
        have hpas : (m + 1).choose (i'' + 2) = m.choose (i'' + 1) + m.choose (i'' + 2) :=
          Nat.choose_succ_succ m (i'' + 1)
        have hr_lt : r < m.choose (i'' + 1) := by omega
        have hm_pos : 0 < m := by omega
        have : NeZero m := ⟨hm_pos.ne'⟩
        let 𝒞' := initSegCard m (i'' + 1) r
        have h𝒞'_init : IsInitSeg 𝒞' (i'' + 1) := isInitSeg_initSegCard m (i'' + 1) r
        have h𝒞'_card : 𝒞'.card = r := card_initSegCard hr_lt.le
        let emb : Fin m ↪ Fin N :=
          ⟨fun j ↦ ⟨j.val, lt_trans j.isLt hm_lt_N⟩,
            fun _ _ h ↦ by ext; simpa using congrArg Fin.val h⟩
        let xm : Fin N := ⟨m, hm_lt_N⟩
        have hxm_not : ∀ t : Finset (Fin m), xm ∉ t.map emb := fun t ↦ by
          simp only [Finset.mem_map, emb, xm, Fin.ext_iff]; rintro ⟨j, _, hj⟩; exact j.isLt.ne hj
        let liftMap : Finset (Fin m) ↪ Finset (Fin N) :=
          ⟨fun t ↦ insert xm (t.map emb), fun t₁ t₂ h ↦ Finset.map_injective emb (by
            simpa [Finset.erase_insert (hxm_not t₁), Finset.erase_insert (hxm_not t₂)] using
              congrArg (fun s ↦ s.erase xm) h)⟩
        let subM : Finset (Fin N) := {x : Fin N | x.val < m}
        let 𝒞₀ := Finset.powersetCard (i'' + 2) subM
        let 𝒞₁ := 𝒞'.map liftMap
        have hdisj : Disjoint 𝒞₀ 𝒞₁ := Finset.disjoint_left.mpr fun _ hs₀ hs₁ ↦ by
          obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hs₁
          exact lt_irrefl m (Finset.mem_filter.mp
            ((Finset.mem_powersetCard.mp hs₀).1 (Finset.mem_insert_self xm _))).2
        have hU_init : IsInitSeg (𝒞₀ ∪ 𝒞₁) (i'' + 2) :=
          isInitSeg_union_lift_fin hm_lt_N h𝒞'_init
        have hU_card : (𝒞₀ ∪ 𝒞₁).card = c := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard,
            card_filter_val_lt hm_lt_N.le, Finset.card_map, h𝒞'_card]
          omega
        have h𝒞eq : 𝒞 = 𝒞₀ ∪ 𝒞₁ := by
          rcases h𝒞.total hU_init with h1 | h2
          · exact Finset.eq_of_subset_of_card_le h1 (by omega)
          · exact (Finset.eq_of_subset_of_card_le h2 (by omega)).symm
        have hfilt_union : 𝒞.filter (fun σ ↦ (0 : Fin N) ∉ σ) =
            𝒞₀.filter (fun σ ↦ (0 : Fin N) ∉ σ) ∪ 𝒞₁.filter (fun σ ↦ (0 : Fin N) ∉ σ) := by
          rw [h𝒞eq, Finset.filter_union]
        have hfilt_disj : Disjoint (𝒞₀.filter fun σ ↦ (0 : Fin N) ∉ σ)
            (𝒞₁.filter fun σ ↦ (0 : Fin N) ∉ σ) :=
          hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have h0subM : (0 : Fin N) ∈ subM :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hm_pos⟩
        have hfilt₀ : 𝒞₀.filter (fun σ ↦ (0 : Fin N) ∉ σ) =
            Finset.powersetCard (i'' + 2) (subM.erase 0) := by
          ext σ
          simp only [Finset.mem_filter, 𝒞₀, Finset.mem_powersetCard, Finset.subset_erase]
          tauto
        have hcard₀ : (𝒞₀.filter fun σ ↦ (0 : Fin N) ∉ σ).card = (m - 1).choose (i'' + 2) := by
          rw [hfilt₀, Finset.card_powersetCard, Finset.card_erase_of_mem h0subM,
            card_filter_val_lt hm_lt_N.le]
        have h0_mem_lift : ∀ t : Finset (Fin m),
            ((0 : Fin N) ∈ liftMap t) ↔ (0 : Fin m) ∈ t := fun t ↦ by
          change (0 : Fin N) ∈ insert xm (t.map emb) ↔ (0 : Fin m) ∈ t
          have hxm0 : (0 : Fin N) ≠ xm := by
            intro h; have hv := congrArg Fin.val h; simp [xm] at hv; omega
          have hemb0 : emb (0 : Fin m) = (0 : Fin N) := by ext; rfl
          rw [Finset.mem_insert, or_iff_right hxm0, ← hemb0, Finset.mem_map']
        have hfilt₁ : 𝒞₁.filter (fun σ ↦ (0 : Fin N) ∉ σ) =
            (𝒞'.filter fun t ↦ (0 : Fin m) ∉ t).map liftMap := by
          ext σ
          simp only [Finset.mem_filter, 𝒞₁, Finset.mem_map]
          constructor
          · rintro ⟨⟨t, ht, rfl⟩, h0⟩
            exact ⟨t, ⟨ht, fun h0t ↦ h0 ((h0_mem_lift t).mpr h0t)⟩, rfl⟩
          · rintro ⟨t, ⟨ht, h0⟩, rfl⟩
            exact ⟨⟨t, ht, rfl⟩, fun h0l ↦ h0 ((h0_mem_lift t).mp h0l)⟩
        have hcard₁ : (𝒞₁.filter fun σ ↦ (0 : Fin N) ∉ σ).card =
            ∑ k : Fin (i'' + 1), if k.val + 1 ≤ Nat.macaulayCascade (i'' + 1) r k then
              (Nat.macaulayCascade (i'' + 1) r k - 1).choose (k.val + 1) else 0 := by
          rw [hfilt₁, Finset.card_map]
          exact ih (by omega) h𝒞'_init h𝒞'_card
        have hcas : Nat.macaulayCascade (i'' + 2) c =
            Fin.snoc (α := fun _ ↦ ℕ) (Nat.macaulayCascade (i'' + 1) r) m := by
          rw [show c = m.choose (i'' + 2) + r by omega]
          exact Nat.macaulayCascade_choose_add (d := i'' + 1) (m := m) (r := r) (by omega)
            hdm hr_lt
        rw [hfilt_union, Finset.card_union_of_disjoint hfilt_disj, hcard₀, hcard₁, hcas]
        conv_rhs =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
        simp_rw [Fin.snoc_castSucc, Fin.snoc_last]
        rw [ite_eq_left hdm, add_comm]

/-- Zero-inclusion count on a colexicographic initial segment: for `N > 0`, `1 ≤ i`, and any
`i`-uniform colexicographic initial segment `𝒞` of cardinality `c` on `Fin N`, the number of sets
in `𝒞` containing `0 : Fin N` equals
`∑ k : Fin i, if k.val + 1 ≤ Nat.macaulayCascade i c k then
(Nat.macaulayCascade i c k - 1).choose k.val else 0`. -/
theorem card_filter_zero_mem_of_isInitSeg {N i c : ℕ} [NeZero N] (hi : 1 ≤ i)
    {𝒞 : Finset (Finset (Fin N))} (h𝒞 : IsInitSeg 𝒞 i) (hc : 𝒞.card = c) :
    (𝒞.filter fun σ ↦ (0 : Fin N) ∈ σ).card =
      ∑ k : Fin i, if k.val + 1 ≤ Nat.macaulayCascade i c k then
        (Nat.macaulayCascade i c k - 1).choose k.val else 0 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := 𝒞) (fun σ ↦ (0 : Fin N) ∈ σ)
  have hnot := card_filter_zero_notMem_of_isInitSeg hi h𝒞 hc
  have hsum := sum_split_cascade_choose (i := i) (c := c) hi
  omega

/-- Zero-exclusion count specialized to `initSegCard N i c`. -/
theorem card_filter_zero_notMem_initSegCard {N i c : ℕ} [NeZero N] (hi : 1 ≤ i)
    (hc : c ≤ N.choose i) :
    ((initSegCard N i c).filter fun σ ↦ (0 : Fin N) ∉ σ).card =
      ∑ k : Fin i, if k.val + 1 ≤ Nat.macaulayCascade i c k then
        (Nat.macaulayCascade i c k - 1).choose (k.val + 1) else 0 :=
  card_filter_zero_notMem_of_isInitSeg hi (isInitSeg_initSegCard N i c) (card_initSegCard hc)

/-- Zero-inclusion count specialized to `initSegCard N i c`. -/
theorem card_filter_zero_mem_initSegCard {N i c : ℕ} [NeZero N] (hi : 1 ≤ i)
    (hc : c ≤ N.choose i) :
    ((initSegCard N i c).filter fun σ ↦ (0 : Fin N) ∈ σ).card =
      ∑ k : Fin i, if k.val + 1 ≤ Nat.macaulayCascade i c k then
        (Nat.macaulayCascade i c k - 1).choose k.val else 0 :=
  card_filter_zero_mem_of_isInitSeg hi (isInitSeg_initSegCard N i c) (card_initSegCard hc)

end PaperLib.Finset.Colex

/-! ### 3. Kruskal--Katona `f`-vector bound, colex complex, and `f`-polynomial characterization -/

namespace PaperLib.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

/-- **Numerical Kruskal--Katona inequality for finite simplicial precomplexes**: for any
`K : PreAbstractSimplicialComplex ι` with `K.faces.Finite` and any `1 ≤ i`,
`Nat.macaulayShadow i (K.augFaceCount i) ≤ K.augFaceCount (i - 1)`. -/
theorem macaulayShadow_augFaceCount_le {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {i : ℕ} (hi : 1 ≤ i) :
    Nat.macaulayShadow i (K.augFaceCount i) ≤ K.augFaceCount (i - 1) := by
  rcases i with _ | _ | j
  · omega
  · rw [augFaceCount_succ, augFaceCount_zero]
    rcases Nat.eq_zero_or_pos (K.faceCount 0) with h0 | hpos
    · rw [h0, Nat.macaulayShadow_zero_right]; exact Nat.zero_le _
    · rw [Nat.macaulayShadow_one hpos]
  · classical
    rw [augFaceCount_succ, show j + 2 - 1 = j + 1 by omega, augFaceCount_succ]
    let 𝒜 := hK.toFinset.filter fun σ ↦ σ.card = j + 2
    let ℬ := hK.toFinset.filter fun σ ↦ σ.card = j + 1
    let V : Finset ι := hK.toFinset.biUnion id
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let encode (σ : Finset ι) : Finset (Fin (Fintype.card V)) := (σ.subtype (· ∈ V)).image e
    have hV_mem : ∀ σ ∈ hK.toFinset, σ ⊆ V := fun σ hσ x hx ↦
      Finset.mem_biUnion.mpr ⟨σ, hσ, hx⟩
    have hcard_encode : ∀ σ, σ ⊆ V → (encode σ).card = σ.card := fun σ hsub ↦ by
      rw [Finset.card_image_of_injOn e.injective.injOn, Finset.card_subtype,
        Finset.filter_true_of_mem fun x hx ↦ hsub hx]
    have hinj : Set.InjOn encode (𝒜 : Set (Finset ι)) := by
      intro σ₁ h₁ σ₂ h₂ heq
      have hsub := Finset.image_injective e.injective heq
      ext x
      have hx_iff (σ : Finset ι) (hσ : σ ⊆ V) :
          (∃ hx : x ∈ V, (⟨x, hx⟩ : V) ∈ σ.subtype (· ∈ V)) ↔ x ∈ σ :=
        ⟨fun ⟨_, h⟩ ↦ Finset.mem_subtype.mp h, fun h ↦ ⟨hσ h, Finset.mem_subtype.mpr h⟩⟩
      rw [← hx_iff σ₁ (hV_mem σ₁ (Finset.mem_filter.mp h₁).1), hsub,
        hx_iff σ₂ (hV_mem σ₂ (Finset.mem_filter.mp h₂).1)]
    let 𝒜' := 𝒜.image encode
    let ℬ' := ℬ.image encode
    have h𝒜'_card : 𝒜'.card = K.faceCount (j + 1) := by
      rw [Finset.card_image_of_injOn hinj, faceCount_eq_card_filter hK (j + 1)]
    have h𝒜'_sized : (𝒜' : Set (Finset (Fin (Fintype.card V)))).Sized (j + 2) := by
      intro σ' hσ'
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hσ')
      have hσf := Finset.mem_filter.mp hσ
      rw [hcard_encode σ (hV_mem σ hσf.1), hσf.2]
    have hsh_sub : ∂ 𝒜' ⊆ ℬ' := by
      intro τ' hτ'
      obtain ⟨σ', hσ', a', ha', rfl⟩ := Finset.mem_shadow_iff.mp hτ'
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha'
      have hbσ : b.val ∈ σ := Finset.mem_subtype.mp hb
      have hσf := Finset.mem_filter.mp hσ
      have hσK : σ ∈ K := hK.mem_toFinset.mp hσf.1
      let τ := σ.erase b.val
      have hτcard : τ.card = j + 1 := by
        rw [Finset.card_erase_of_mem hbσ, hσf.2]; omega
      have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
      have hτK : τ ∈ K := (K.isRelLowerSet_faces hσK).2 (Finset.erase_subset _ _) hτne
      have hτℬ : τ ∈ ℬ := Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr hτK, hτcard⟩
      refine Finset.mem_image.mpr ⟨τ, hτℬ, ?_⟩
      ext y
      simp only [encode, Finset.mem_image, Finset.mem_subtype, Finset.mem_erase, τ]
      constructor
      · rintro ⟨z, ⟨hzne, hzσ⟩, rfl⟩
        exact ⟨fun h ↦ hzne (congrArg Subtype.val (e.injective h)),
          ⟨z, hzσ, rfl⟩⟩
      · rintro ⟨hyne, z, hzσ, rfl⟩
        exact ⟨z, ⟨fun h ↦ hyne (congrArg e (Subtype.ext h)), hzσ⟩, rfl⟩
    have hkk := Finset.macaulayShadow_card_le_card_shadow (by omega : 1 ≤ j + 2) h𝒜'_sized
    have hcard_le : (∂ 𝒜').card ≤ K.faceCount j := by
      calc (∂ 𝒜').card ≤ ℬ'.card := Finset.card_le_card hsh_sub
        _ ≤ ℬ.card := Finset.card_image_le
        _ = K.faceCount j := (faceCount_eq_card_filter hK j).symm
    rw [h𝒜'_card] at hkk
    exact hkk.trans hcard_le

end PaperLib.PreAbstractSimplicialComplex

namespace PaperLib.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

/-- **Numerical Kruskal--Katona inequality for finite abstract simplicial complexes**: for any
`K : AbstractSimplicialComplex ι` with `K.faces.Finite` and any `1 ≤ i`,
`Nat.macaulayShadow i (K.toPreAbstractSimplicialComplex.augFaceCount i) ≤
K.toPreAbstractSimplicialComplex.augFaceCount (i - 1)`. -/
theorem macaulayShadow_augFaceCount_le {ι : Type*} {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {i : ℕ} (hi : 1 ≤ i) :
    Nat.macaulayShadow i (K.toPreAbstractSimplicialComplex.augFaceCount i) ≤
      K.toPreAbstractSimplicialComplex.augFaceCount (i - 1) :=
  PreAbstractSimplicialComplex.macaulayShadow_augFaceCount_le hK hi

/-- Canonical colexicographic abstract simplicial complex on `Fin (c 1)` whose `i`-element faces
(`1 ≤ i ≤ d`) form the colexicographic initial segment
`PaperLib.Finset.Colex.initSegCard (c 1) i (c i)`. -/
noncomputable def colexComplex (c : ℕ → ℕ) (d : ℕ) (hc1 : 1 ≤ c 1) (hd : 1 ≤ d)
    (hkk : ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (c i) ≤ c (i - 1)) :
    AbstractSimplicialComplex (Fin (c 1)) where
  faces := {σ : Finset (Fin (c 1)) |
    σ.card ∈ Finset.Icc 1 d ∧ σ ∈ Finset.Colex.initSegCard (c 1) σ.card (c σ.card)}
  isRelLowerSet_faces := by
    have hle_ch := Finset.Colex.le_choose_of_forall_macaulayShadow_le c hd hkk
    have herase : ∀ ρ : Finset (Fin (c 1)),
        ρ.card ∈ Finset.Icc 1 d → ρ ∈ Finset.Colex.initSegCard (c 1) ρ.card (c ρ.card) →
        2 ≤ ρ.card → ∀ a ∈ ρ,
        (ρ.erase a).card ∈ Finset.Icc 1 d ∧
          ρ.erase a ∈ Finset.Colex.initSegCard (c 1) (ρ.erase a).card (c (ρ.erase a).card) := by
      intro ρ hρI hρinit hρ2 a ha
      rw [Finset.mem_Icc] at hρI
      have hcard_er : (ρ.erase a).card = ρ.card - 1 := Finset.card_erase_of_mem ha
      have hI_er : (ρ.erase a).card ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine ⟨hI_er, ?_⟩
      rw [hcard_er]
      have hsub := Finset.Colex.shadow_initSegCard_subset_of_le
        (hle_ch ρ.card (Finset.mem_Icc.mpr hρI))
        (hle_ch (ρ.card - 1) (hcard_er ▸ hI_er))
        (hkk ρ.card (Finset.mem_Icc.mpr ⟨hρ2, hρI.2⟩))
      exact hsub (Finset.erase_mem_shadow hρinit ha)
    intro σ ⟨hσI, hσinit⟩
    refine ⟨Finset.card_pos.mp (by have := (Finset.mem_Icc.mp hσI).1; omega), ?_⟩
    intro τ hτσ hτne
    have hstep : ∀ n (σ' : Finset (Fin (c 1))),
        (σ' \ τ).card = n → τ ⊆ σ' →
        σ'.card ∈ Finset.Icc 1 d →
        σ' ∈ Finset.Colex.initSegCard (c 1) σ'.card (c σ'.card) →
        τ.card ∈ Finset.Icc 1 d ∧ τ ∈ Finset.Colex.initSegCard (c 1) τ.card (c τ.card) := by
      intro n
      induction n with
      | zero =>
        intro σ' hn hsub hI hinit
        have heq : σ' = τ := by
          have hsdiff : σ' \ τ = ∅ := Finset.card_eq_zero.mp hn
          exact le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsdiff) hsub
        subst heq; exact ⟨hI, hinit⟩
      | succ k ih =>
        intro σ' hn hsub hI hinit
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (σ' \ τ).card)
        obtain ⟨haσ', haτ⟩ := Finset.mem_sdiff.mp ha
        have hτ2 : 1 ≤ τ.card := Finset.card_pos.mpr hτne
        have hsub' : τ ⊆ σ'.erase a := Finset.subset_erase.mpr ⟨hsub, haτ⟩
        have hσ'2 : 2 ≤ σ'.card := by
          have : τ.card < σ'.card :=
            Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨a, haσ', haτ⟩)
          omega
        obtain ⟨hI', hinit'⟩ := herase σ' hI hinit hσ'2 a haσ'
        have hn' : (σ'.erase a \ τ).card = k := by
          rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem ha, hn]
          omega
        exact ih (σ'.erase a) hn' hsub' hI' hinit'
    exact hstep (σ \ τ).card σ rfl hτσ hσI hσinit
  singleton_mem v := by
    refine ⟨Finset.mem_Icc.mpr ⟨by simp, by simpa using hd⟩, ?_⟩
    rw [Finset.card_singleton]
    have hinit := Finset.Colex.isInitSeg_initSegCard (c 1) 1 (c 1)
    have hcard : (Finset.Colex.initSegCard (c 1) 1 (c 1)).card = c 1 :=
      Finset.Colex.card_initSegCard (by simp)
    have hne : (Finset.Colex.initSegCard (c 1) 1 (c 1)).Nonempty :=
      Finset.card_pos.mp (hcard.symm ▸ hc1)
    obtain ⟨s, hs1, hs_eq⟩ := hinit.exists_initSeg hne
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hs1
    have hsub : Finset.Colex.initSeg ({w} : Finset (Fin (c 1))) ⊆
        (Finset.Iic w).map ⟨singleton, Finset.singleton_injective⟩ := by
      intro t ht
      rw [Finset.Colex.mem_initSeg] at ht
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp ht.1.symm
      exact Finset.mem_map.mpr ⟨x, Finset.mem_Iic.mpr
        (Finset.Colex.singleton_le_singleton.mp ht.2), rfl⟩
    have hle : c 1 ≤ w.val + 1 := by
      have hc_le := Finset.card_le_card hsub
      rw [← hs_eq, hcard, Finset.card_map, Fin.card_Iic] at hc_le
      exact hc_le
    have hvw : v ≤ w := Fin.le_def.mpr (by have := v.isLt; omega)
    rw [hs_eq, Finset.Colex.mem_initSeg]
    exact ⟨rfl, Finset.Colex.singleton_le_singleton.mpr hvw⟩

/-- Membership characterization for `PaperLib.AbstractSimplicialComplex.colexComplex`. -/
@[simp, grind =]
theorem mem_colexComplex_iff {c : ℕ → ℕ} {d : ℕ} (hc1 : 1 ≤ c 1) (hd : 1 ≤ d)
    (hkk : ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (c i) ≤ c (i - 1))
    {σ : Finset (Fin (c 1))} :
    σ ∈ colexComplex c d hc1 hd hkk ↔
      σ.card ∈ Finset.Icc 1 d ∧ σ ∈ Finset.Colex.initSegCard (c 1) σ.card (c σ.card) :=
  Iff.rfl

/-- Every face of `colexComplex c d hc1 hd hkk` has cardinality at most `d`. -/
theorem card_le_of_mem_colexComplex {c : ℕ → ℕ} {d : ℕ} (hc1 : 1 ≤ c 1) (hd : 1 ≤ d)
    (hkk : ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (c i) ≤ c (i - 1))
    {σ : Finset (Fin (c 1))} (hσ : σ ∈ colexComplex c d hc1 hd hkk) : σ.card ≤ d :=
  (Finset.mem_Icc.mp ((mem_colexComplex_iff hc1 hd hkk).mp hσ).1).2

/-- The dimension of `colexComplex c d hc1 hd hkk` is at most `d - 1`. -/
theorem dimension_colexComplex_le {c : ℕ → ℕ} {d : ℕ} (hc1 : 1 ≤ c 1) (hd : 1 ≤ d)
    (hkk : ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (c i) ≤ c (i - 1)) :
    (colexComplex c d hc1 hd hkk).dimension ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
  rw [dimension_le_iff]
  intro σ hσ
  have hcard : σ.card ≤ d := card_le_of_mem_colexComplex hc1 hd hkk hσ
  exact_mod_cast Nat.sub_le_sub_right hcard 1

/-- `colexComplex c d hc1 hd hkk` has finitely many faces. -/
theorem finite_faces_colexComplex {c : ℕ → ℕ} {d : ℕ} (hc1 : 1 ≤ c 1) (hd : 1 ≤ d)
    (hkk : ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (c i) ≤ c (i - 1)) :
    (colexComplex c d hc1 hd hkk).faces.Finite := Set.toFinite _

private theorem filter_card_colexComplex_eq {c : ℕ → ℕ} {d : ℕ} (hc1 : 1 ≤ c 1) (hd : 1 ≤ d)
    (hkk : ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (c i) ≤ c (i - 1))
    {i : ℕ} (hi : i ∈ Finset.Icc 1 d) :
    ((finite_faces_colexComplex hc1 hd hkk).toFinset.filter fun σ ↦ σ.card = i) =
      Finset.Colex.initSegCard (c 1) i (c i) := by
  ext σ
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  change σ ∈ colexComplex c d hc1 hd hkk ∧ σ.card = i ↔
    σ ∈ Finset.Colex.initSegCard (c 1) i (c i)
  rw [mem_colexComplex_iff]
  refine ⟨fun ⟨⟨_, hinit⟩, hc⟩ ↦ hc ▸ hinit, fun hinit ↦ ?_⟩
  have hcard : σ.card = i := (Finset.Colex.isInitSeg_initSegCard (c 1) i (c i)).1 hinit
  exact ⟨⟨hcard ▸ hi, hcard ▸ hinit⟩, hcard⟩

/-- Augmented face counts of `colexComplex c d hc1 hd hkk`: for `i ∈ Finset.Icc 1 d`,
`\tilde{f}_i(colexComplex) = c i`. -/
theorem augFaceCount_colexComplex_eq {c : ℕ → ℕ} {d : ℕ} (hc1 : 1 ≤ c 1) (hd : 1 ≤ d)
    (hkk : ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (c i) ≤ c (i - 1))
    {i : ℕ} (hi : i ∈ Finset.Icc 1 d) :
    (colexComplex c d hc1 hd hkk).toPreAbstractSimplicialComplex.augFaceCount i = c i := by
  have hi_pos : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [PreAbstractSimplicialComplex.augFaceCount_succ,
    PreAbstractSimplicialComplex.faceCount_def]
  have hset : {σ : Finset (Fin (c 1)) |
      σ ∈ (colexComplex c d hc1 hd hkk).toPreAbstractSimplicialComplex ∧ σ.card = k + 1} =
      (Finset.Colex.initSegCard (c 1) (k + 1) (c (k + 1)) : Set (Finset (Fin (c 1)))) := by
    rw [← filter_card_colexComplex_eq hc1 hd hkk hi]
    ext σ
    simp only [Set.mem_ofPred_eq, mem_toPreAbstractSimplicialComplex, Finset.mem_coe,
      Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  rw [hset, Set.ncard_coe_finset]
  exact Finset.Colex.card_initSegCard
    (Finset.Colex.le_choose_of_forall_macaulayShadow_le c hd hkk (k + 1) hi)

/-- Rank-`d` `f`-polynomial of `colexComplex c d hc1 hd hkk`. -/
theorem fPolynomial_colexComplex {c : ℕ → ℕ} {d : ℕ} (hc1 : 1 ≤ c 1) (hd : 1 ≤ d)
    (hkk : ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (c i) ≤ c (i - 1)) :
    (colexComplex c d hc1 hd hkk).toPreAbstractSimplicialComplex.fPolynomial d =
      1 + ∑ i ∈ Finset.Icc 1 d, Polynomial.C (c i : ℤ) * Polynomial.X ^ i := by
  rw [PreAbstractSimplicialComplex.fPolynomial_def, Finset.sum_range_succ',
    PreAbstractSimplicialComplex.augFaceCount_zero]
  simp only [Nat.cast_one, map_one, pow_zero, mul_one, add_comm]
  congr 1
  rw [show Finset.Icc 1 d = (Finset.range d).map ⟨Nat.succ, Nat.succ_injective⟩ by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hx1, hxd⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨k, hk, hkx⟩ ↦ by omega⟩,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k + 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩
  rw [Function.Embedding.coeFn_mk, augFaceCount_colexComplex_eq hc1 hd hkk hk']

/-- Zero-exclusion count on `colexComplex c d hc1 hd hkk` in cardinality `i ∈ Finset.Icc 1 d`. -/
theorem card_filter_zero_notMem_colexComplex {c : ℕ → ℕ} {d : ℕ} (hc1 : 1 ≤ c 1) (hd : 1 ≤ d)
    (hkk : ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (c i) ≤ c (i - 1))
    [NeZero (c 1)] {i : ℕ} (hi : i ∈ Finset.Icc 1 d) :
    ((finite_faces_colexComplex hc1 hd hkk).toFinset.filter fun σ ↦
        σ.card = i ∧ (0 : Fin (c 1)) ∉ σ).card =
      ∑ k : Fin i, if k.val + 1 ≤ Nat.macaulayCascade i (c i) k then
        (Nat.macaulayCascade i (c i) k - 1).choose (k.val + 1) else 0 := by
  have hfilt : ((finite_faces_colexComplex hc1 hd hkk).toFinset.filter fun σ ↦
      σ.card = i ∧ (0 : Fin (c 1)) ∉ σ) =
      (Finset.Colex.initSegCard (c 1) i (c i)).filter fun σ ↦ (0 : Fin (c 1)) ∉ σ := by
    rw [← filter_card_colexComplex_eq hc1 hd hkk hi]
    ext σ; simp only [Finset.mem_filter]; tauto
  rw [hfilt]
  exact Finset.Colex.card_filter_zero_notMem_initSegCard (Finset.mem_Icc.mp hi).1
    (Finset.Colex.le_choose_of_forall_macaulayShadow_le c hd hkk i hi)

/-- Zero-inclusion count on `colexComplex c d hc1 hd hkk` in cardinality `i ∈ Finset.Icc 1 d`. -/
theorem card_filter_zero_mem_colexComplex {c : ℕ → ℕ} {d : ℕ} (hc1 : 1 ≤ c 1) (hd : 1 ≤ d)
    (hkk : ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (c i) ≤ c (i - 1))
    [NeZero (c 1)] {i : ℕ} (hi : i ∈ Finset.Icc 1 d) :
    ((finite_faces_colexComplex hc1 hd hkk).toFinset.filter fun σ ↦
        σ.card = i ∧ (0 : Fin (c 1)) ∈ σ).card =
      ∑ k : Fin i, if k.val + 1 ≤ Nat.macaulayCascade i (c i) k then
        (Nat.macaulayCascade i (c i) k - 1).choose k.val else 0 := by
  have hfilt : ((finite_faces_colexComplex hc1 hd hkk).toFinset.filter fun σ ↦
      σ.card = i ∧ (0 : Fin (c 1)) ∈ σ) =
      (Finset.Colex.initSegCard (c 1) i (c i)).filter fun σ ↦ (0 : Fin (c 1)) ∈ σ := by
    rw [← filter_card_colexComplex_eq hc1 hd hkk hi]
    ext σ; simp only [Finset.mem_filter]; tauto
  rw [hfilt]
  exact Finset.Colex.card_filter_zero_mem_initSegCard (Finset.mem_Icc.mp hi).1
    (Finset.Colex.le_choose_of_forall_macaulayShadow_le c hd hkk i hi)

private lemma kruskalKatona_mp_aux {ι : Type*} {K : AbstractSimplicialComplex ι}
    {f : Polynomial ℕ} {d : ℕ} (hK : K.faces.Finite)
    (hf : K.toPreAbstractSimplicialComplex.fPolynomial d = f.map (Nat.castRingHom ℤ)) :
    f.coeff 0 = 1 ∧ f.natDegree ≤ d ∧
      ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (f.coeff i) ≤ f.coeff (i - 1) := by
  have hcoeff : ∀ j : ℕ, (f.coeff j : ℤ) =
      if j ≤ d then (K.toPreAbstractSimplicialComplex.augFaceCount j : ℤ) else 0 := fun j ↦ by
    have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff j) hf
    simpa [PreAbstractSimplicialComplex.coeff_fPolynomial] using hc.symm
  have hcoeff_le : ∀ j ≤ d, f.coeff j = K.toPreAbstractSimplicialComplex.augFaceCount j :=
    fun j hj ↦ by exact_mod_cast (hcoeff j).trans (ite_eq_left hj)
  refine ⟨?_, ?_, ?_⟩
  · simpa [PreAbstractSimplicialComplex.augFaceCount_zero] using hcoeff_le 0 (Nat.zero_le d)
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    exact_mod_cast (hcoeff j).trans (ite_eq_right (not_le.mpr hj))
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [hcoeff_le i hi.2, hcoeff_le (i - 1) (by omega)]
    exact macaulayShadow_augFaceCount_le hK (by omega)

private lemma fPolynomial_colexComplex_eq_map {f : Polynomial ℕ} {d : ℕ}
    (hf0 : f.coeff 0 = 1) (hdeg : f.natDegree ≤ d) (hf1 : 1 ≤ f.coeff 1) (hd : 1 ≤ d)
    (hkk : ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (f.coeff i) ≤ f.coeff (i - 1)) :
    (colexComplex f.coeff d hf1 hd hkk).toPreAbstractSimplicialComplex.fPolynomial d =
      f.map (Nat.castRingHom ℤ) := by
  ext j
  rw [PreAbstractSimplicialComplex.coeff_fPolynomial, Polynomial.coeff_map]
  simp only [eq_natCast]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [PreAbstractSimplicialComplex.augFaceCount_zero, hf0, Nat.cast_one]
    · rw [augFaceCount_colexComplex_eq hf1 hd hkk (Finset.mem_Icc.mpr ⟨hj_pos, hj⟩)]
  · rw [ite_eq_right hj]
    have h0 : f.coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
    simp [h0]

/-- **Kruskal--Katona characterization for nonempty finite abstract simplicial complexes**: when
`0 < f.coeff 1`, `f : Polynomial ℕ` is the rank-`d` `f`-polynomial of a nonempty finite
`AbstractSimplicialComplex V` whose faces have cardinality at most `d` if and only if
`f.coeff 0 = 1`, `f.natDegree ≤ d`, and `Nat.macaulayShadow i (f.coeff i) ≤ f.coeff (i - 1)` for
all `i ∈ Finset.Icc 2 d`. -/
theorem kruskalKatona_fPolynomial_iff_of_pos {f : Polynomial ℕ} {d : ℕ} (hf1 : 0 < f.coeff 1) :
    (∃ (V : Type) (K : AbstractSimplicialComplex V), K.faces.Finite ∧ Nonempty V ∧
        (∀ σ ∈ K, σ.card ≤ d) ∧
        K.toPreAbstractSimplicialComplex.fPolynomial d = f.map (Nat.castRingHom ℤ)) ↔
      f.coeff 0 = 1 ∧ f.natDegree ≤ d ∧
        ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (f.coeff i) ≤ f.coeff (i - 1) := by
  constructor
  · rintro ⟨_, K, hK, _, _, hf⟩
    exact kruskalKatona_mp_aux hK hf
  · rintro ⟨hf0, hdeg, hkk⟩
    have hd : 1 ≤ d := by
      have h1 : 1 ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero (by omega)
      omega
    have hne : Nonempty (Fin (f.coeff 1)) := ⟨⟨0, hf1⟩⟩
    refine ⟨Fin (f.coeff 1), colexComplex f.coeff d hf1 hd hkk, Set.toFinite _, hne, ?_, ?_⟩
    · intro σ hσ; exact card_le_of_mem_colexComplex hf1 hd hkk hσ
    · exact fPolynomial_colexComplex_eq_map hf0 hdeg hf1 hd hkk

/-- **Kruskal--Katona characterization of simplicial `f`-polynomials**: a polynomial
`f : Polynomial ℕ` equals the rank-`d` `f`-polynomial of a finite `AbstractSimplicialComplex V`
whose faces have cardinality at most `d` if and only if `f.coeff 0 = 1`, `f.natDegree ≤ d`, and
`Nat.macaulayShadow i (f.coeff i) ≤ f.coeff (i - 1)` for all `i ∈ Finset.Icc 2 d`. -/
theorem kruskalKatona_fPolynomial_iff (f : Polynomial ℕ) (d : ℕ) :
    (∃ (V : Type) (K : AbstractSimplicialComplex V), K.faces.Finite ∧
        (∀ σ ∈ K, σ.card ≤ d) ∧
        K.toPreAbstractSimplicialComplex.fPolynomial d = f.map (Nat.castRingHom ℤ)) ↔
      f.coeff 0 = 1 ∧ f.natDegree ≤ d ∧
        ∀ i ∈ Finset.Icc 2 d, Nat.macaulayShadow i (f.coeff i) ≤ f.coeff (i - 1) := by
  rcases Nat.eq_zero_or_pos (f.coeff 1) with hf1 | hf1
  · constructor
    · rintro ⟨_, K, hK, _, hf⟩
      exact kruskalKatona_mp_aux hK hf
    · rintro ⟨hf0, hdeg, hkk⟩
      have hf_eq_one : f = 1 := by
        ext j
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simpa using hf0
        · rw [Polynomial.coeff_one, ite_eq_right (by omega)]
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj)
          · by_cases hjd : j ≤ d
            · have hle := Finset.Colex.le_choose_of_forall_macaulayShadow_le f.coeff hd hkk j
                (Finset.mem_Icc.mpr ⟨hj, hjd⟩)
              rw [hf1, Nat.choose_eq_zero_of_lt hj] at hle
              omega
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
      refine ⟨Fin 0, ⊥, Set.toFinite _, fun σ hσ ↦ ?_, ?_⟩
      · obtain ⟨v, _⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
        exact v.elim0
      · rw [hf_eq_one, Polynomial.map_one]
        ext j
        rw [PreAbstractSimplicialComplex.coeff_fPolynomial, Polynomial.coeff_one]
        by_cases hj0 : j = 0
        · subst hj0; simp [PreAbstractSimplicialComplex.augFaceCount_zero]
        · rw [ite_eq_right hj0]
          split_ifs with hjd
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            rw [PreAbstractSimplicialComplex.augFaceCount_succ,
              PreAbstractSimplicialComplex.faceCount_def]
            have hempty : {σ : Finset (Fin 0) |
                σ ∈ (⊥ : AbstractSimplicialComplex (Fin 0)).toPreAbstractSimplicialComplex ∧
                σ.card = k + 1} = ∅ :=
              Set.eq_empty_of_forall_notMem fun σ ⟨hσ, _⟩ ↦ by
                obtain ⟨v, _⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp
                  (mem_toPreAbstractSimplicialComplex.mp hσ)
                exact v.elim0
            rw [hempty, Set.ncard_empty, Nat.cast_zero]
          · rfl
  · constructor
    · rintro ⟨_, K, hK, _, hf⟩
      exact kruskalKatona_mp_aux hK hf
    · intro h
      obtain ⟨V, K, hK, _, hcard, hf⟩ := (kruskalKatona_fPolynomial_iff_of_pos hf1).mpr h
      exact ⟨V, K, hK, hcard, hf⟩

/-- Realizable `[Nontrivial]` witness: `1 + 4 X + 4 X^2` is the rank-`2` `f`-polynomial of a
nonempty finite abstract simplicial complex of dimension `≤ 1` (e.g. a `4`-cycle on `Fin 4`). -/
theorem exists_fPolynomial_one_add_four_X_add_four_X_sq :
    ∃ (V : Type) (K : AbstractSimplicialComplex V), K.faces.Finite ∧ Nonempty V ∧
      (∀ σ ∈ K, σ.card ≤ 2) ∧
      K.toPreAbstractSimplicialComplex.fPolynomial 2 =
        (1 + 4 * Polynomial.X + 4 * Polynomial.X ^ 2 : Polynomial ℕ).map (Nat.castRingHom ℤ) := by
  let f : Polynomial ℕ := 1 + 4 * Polynomial.X + 4 * Polynomial.X ^ 2
  have hc0 : f.coeff 0 = 1 := by simp [f, Polynomial.coeff_X]
  have hc1 : f.coeff 1 = 4 := by simp [f, Polynomial.coeff_one, Polynomial.coeff_X]
  have hc2 : f.coeff 2 = 4 := by simp [f, Polynomial.coeff_one, Polynomial.coeff_X]
  have hdeg : f.natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le).trans (by simp))))
      ((Polynomial.natDegree_mul_le).trans (by simp)))
  have hsh2 : Nat.macaulayShadow 2 4 = 4 := by
    have h1 := Nat.macaulayShadow_choose_add (d := 1) (m := 3) (r := 1) le_rfl (by omega)
      (by decide : 1 < Nat.choose 3 1)
    have h4 : Nat.choose 3 2 + 1 = 4 := by decide
    rw [h4, Nat.macaulayShadow_one le_rfl] at h1
    simpa using h1
  have hkk : ∀ i ∈ Finset.Icc 2 2, Nat.macaulayShadow i (f.coeff i) ≤ f.coeff (i - 1) := by
    intro i hi
    have hi2 : i = 2 := by have := Finset.mem_Icc.mp hi; omega
    subst hi2
    rw [hc2, hc1, hsh2]
  exact (kruskalKatona_fPolynomial_iff_of_pos (by omega : 0 < f.coeff 1)).mpr ⟨hc0, hdeg, hkk⟩

/-- Non-realizable `[Nontrivial]` witness: `1 + 2 X + 2 X^2` fails the Kruskal--Katona shadow
bound (`∂_2(2) = 3 > 2`) and is not the rank-`2` `f`-polynomial of any finite abstract
simplicial complex of face cardinality at most `2`. -/
theorem not_exists_fPolynomial_one_add_two_X_add_two_X_sq :
    ¬ ∃ (V : Type) (K : AbstractSimplicialComplex V), K.faces.Finite ∧
      (∀ σ ∈ K, σ.card ≤ 2) ∧
      K.toPreAbstractSimplicialComplex.fPolynomial 2 =
        (1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℕ).map (Nat.castRingHom ℤ) := by
  let f : Polynomial ℕ := 1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2
  rw [kruskalKatona_fPolynomial_iff f 2]
  rintro ⟨_, _, hkk⟩
  have hsh : Nat.macaulayShadow 2 (f.coeff 2) ≤ f.coeff 1 :=
    hkk 2 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  have hc1 : f.coeff 1 = 2 := by simp [f, Polynomial.coeff_one, Polynomial.coeff_X]
  have hc2 : f.coeff 2 = 2 := by simp [f, Polynomial.coeff_one, Polynomial.coeff_X]
  have hsh2 : Nat.macaulayShadow 2 2 = 3 := by
    have h1 := Nat.macaulayShadow_choose_add (d := 1) (m := 2) (r := 1) le_rfl le_rfl
      (by decide : 1 < Nat.choose 2 1)
    have h2 : Nat.choose 2 2 + 1 = 2 := by decide
    rw [h2, Nat.macaulayShadow_one le_rfl] at h1
    simpa using h1
  rw [hc2, hc1, hsh2] at hsh
  omega

end PaperLib.AbstractSimplicialComplex
