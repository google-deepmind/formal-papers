module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic

import Mathlib.Order.Bounds.Basic

/-!
# Definable Choice in Geometric O-Minimal Structures on `ℝ`

Establishes canonical first-order definable choice for arbitrary geometric o-minimal structures
`Real.OMinimalStructure` on `ℝ` under standard Lean axioms, using the five-case canonical
selection on finite unions of points and open intervals along one-dimensional fibers and lifting
to arbitrary finite fiber dimensions by induction.

## Main declarations

- `Real.OMinimalStructure.exists_isDefinableFun_choice_snoc`: one-dimensional definable choice
  selecting a definable function `f : (Fin n → ℝ) → ℝ` on `{x | ∃ t, Fin.snoc x t ∈ A}` from
  any definable subset `A ⊆ Fin (n + 1) → ℝ`.
- `Real.OMinimalStructure.exists_isDefinableMap_choice`: multivariate definable choice for
  `A ⊆ Fin (n + m) → ℝ` by induction on the fiber dimension `m`.
- `Real.OMinimalStructure.exists_isDefinableMap_choice_fin_one`,
  `Real.OMinimalStructure.exists_isDefinableMap_choice_cons`: one-parameter definable curve
  selection specializations (`n = 1` with `Fin.append` and `Fin.cons`).
- `Real.OMinimalStructure.exists_isDefinableFun_choice_sq_lt_sq_witness`: concrete non-vacuity
  witness on `{z : Fin 2 → ℝ | z 0 ^ 2 < z 1 ^ 2}` valid in every o-minimal structure on `ℝ`.

## References

* Dohyun Kim, Hansol Park, Woojoo Shim, *Higher-order interaction model from geometric
  measurements*, arXiv:2211.13001 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

open Set MvPolynomial

namespace OMinimalStructure

/-! ### Auxiliary Tuple, Definability, and Interval-Algebra Lemmas -/

private lemma append_snoc {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (t : ℝ) :
    Fin.append x (Fin.snoc y t) = Fin.snoc (Fin.append x y) t := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (Fin.lastCases ?_ fun c ↦ ?_) i
  · rw [Fin.append_left, show Fin.castAdd (m + 1) a = (Fin.castAdd m a).castSucc by ext; simp,
      Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right, Fin.snoc_last,
      show Fin.natAdd n (Fin.last m) = Fin.last (n + m) by ext; simp]
    exact (Fin.snoc_last (α := fun _ ↦ ℝ) t (Fin.append x y)).symm
  · rw [Fin.append_right, Fin.snoc_castSucc,
      show Fin.natAdd n c.castSucc = (Fin.natAdd n c).castSucc by ext; simp,
      Fin.snoc_castSucc, Fin.append_right]

private lemma isDefinable_iInter_fin {D : OMinimalStructure} {k m : ℕ}
    {F : Fin k → Set (Fin m → ℝ)} (hF : ∀ i : Fin k, D.IsDefinable (F i)) :
    D.IsDefinable (⋂ i : Fin k, F i) := by
  induction k with
  | zero => exact (IsDefinable.univ D m).of_eq (by ext x; simp)
  | succ k ih =>
    exact ((hF 0).inter (ih fun i ↦ hF i.succ)).of_eq (by
      ext x
      simpa only [mem_inter_iff, mem_iInter] using (@Fin.forall_fin_succ k (x ∈ F ·)).symm)

private lemma isDefinable_fiber_snoc {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin (n + 1) → ℝ)} (hA : D.IsDefinable A) (x : Fin n → ℝ) :
    D.IsDefinable {z : Fin 1 → ℝ | Fin.snoc x (z 0) ∈ A} := by
  let σ : Fin (n + 1) → Fin (1 + n) := Fin.lastCases 0 (fun i ↦ Fin.natAdd 1 i)
  let eqCoord : Fin n → Set (Fin (1 + n) → ℝ) := fun i ↦ {w | w (Fin.natAdd 1 i) = x i}
  have heqCoord : ∀ i, D.IsDefinable (eqCoord i) := fun i ↦
    (IsDefinable.poly_zero D (X (Fin.natAdd 1 i) - C (x i))).of_eq
      (by ext w; simp [eqCoord, sub_eq_zero])
  refine ((hA.preimage_coord σ).inter (isDefinable_iInter_fin heqCoord)).exists_append.of_eq ?_
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, eqCoord]
  refine ⟨fun ⟨y, hyA, hyx⟩ ↦ ?_, fun hxA ↦ ⟨x, ?_, fun _ ↦ Fin.append_right ..⟩⟩
  · have hy_eq : y = x := funext fun i ↦ by simpa [Fin.append_right] using hyx i
    convert hyA using 1
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Function.comp_apply, σ, Fin.lastCases_last, Fin.snoc_last]
      rw [show (0 : Fin (1 + n)) = Fin.castAdd n 0 from rfl, Fin.append_left]
    · simp [σ, Fin.append_right, hy_eq]
  · convert hxA using 1
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Function.comp_apply, σ, Fin.lastCases_last, Fin.snoc_last]
      rw [show (0 : Fin (1 + n)) = Fin.castAdd n 0 from rfl, Fin.append_left]
    · simp [σ, Fin.append_right]

private lemma isFiniteUnionOfPointsAndIntervals_fiber_snoc {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin (n + 1) → ℝ)} (hA : D.IsDefinable A) (x : Fin n → ℝ) :
    ({t : ℝ | Fin.snoc x t ∈ A}).IsFiniteUnionOfPointsAndIntervals := by
  convert (isDefinable_fiber_snoc hA x).isFiniteUnionOfPointsAndIntervals_fin_one using 1
  ext t
  simp

private lemma bddBelow_of_isFiniteUnionOfPointsAndIntervals {S : Set ℝ}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) (hne_univ : S ≠ Set.univ)
    (hno_ray : ¬ ∃ b₀ : ℝ, ∀ u < b₀, u ∈ S) : BddBelow S := by
  rcases hS with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  have hℐ_bdd : ∀ I ∈ ℐ, BddBelow I := fun I hImem ↦ by
    rcases hI I hImem with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · exact bddBelow_empty
    · exact False.elim (hne_univ (Set.eq_univ_of_forall fun u ↦ Or.inr ⟨Set.univ, hImem, trivial⟩))
    · exact False.elim (hno_ray ⟨b, fun u hu ↦ Or.inr ⟨Set.Iio b, hImem, hu⟩⟩)
    · exact bddBelow_Ioi
    · exact bddBelow_Ioo
  have hsU : BddBelow (⋃₀ ℐ) := by
    rw [Set.sUnion_eq_biUnion]
    exact hℐ.bddBelow_biUnion.mpr fun I hImem ↦ hℐ_bdd I hImem
  exact hP.bddBelow.union hsU

private lemma exists_Ioo_dichotomy_of_isOpenIntervalOrRay {m : ℝ} {I : Set ℝ}
    (hI : I.IsOpenIntervalOrRay) :
    ∃ b > m, Set.Ioo m b ⊆ I ∨ Disjoint (Set.Ioo m b) I := by
  rcases hI with rfl | rfl | ⟨d, rfl⟩ | ⟨a, rfl⟩ | ⟨a, d, rfl⟩
  · exact ⟨m + 1, lt_add_one m, Or.inr (Set.disjoint_empty _)⟩
  · exact ⟨m + 1, lt_add_one m, Or.inl (Set.subset_univ _)⟩
  · by_cases hmd : m < d
    · exact ⟨d, hmd, Or.inl Set.Ioo_subset_Iio_self⟩
    · exact ⟨m + 1, lt_add_one m,
        Or.inr (Set.disjoint_left.mpr fun u hu hud ↦ hmd (hu.1.trans hud))⟩
  · by_cases hma : m < a
    · exact ⟨a, hma, Or.inr (Set.disjoint_left.mpr fun u hu hua ↦ by
        linarith [hu.2, show a < u from hua])⟩
    · exact ⟨m + 1, lt_add_one m, Or.inl fun u hu ↦ (not_lt.mp hma).trans_lt hu.1⟩
  · by_cases hma : m < a
    · exact ⟨a, hma, Or.inr (Set.disjoint_left.mpr fun u hu hua ↦ by linarith [hu.2, hua.1])⟩
    · by_cases hmd : m < d
      · exact ⟨d, hmd, Or.inl fun u hu ↦ ⟨(not_lt.mp hma).trans_lt hu.1, hu.2⟩⟩
      · exact ⟨m + 1, lt_add_one m,
          Or.inr (Set.disjoint_left.mpr fun u hu hud ↦ hmd (hu.1.trans hud.2))⟩

private lemma exists_Ioo_subset_of_isFiniteUnionOfPointsAndIntervals {S : Set ℝ}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) (hS_ne : S.Nonempty) (hS_bdd : BddBelow S)
    (hnot_mem : sInf S ∉ S) : ∃ b > sInf S, Set.Ioo (sInf S) b ⊆ S := by
  classical
  rcases hS with ⟨P, ℐ, hP, hℐ, hI, hSeq⟩
  let m : ℝ := sInf S
  have hPgt_fin : (P ∩ Set.Ioi m).Finite := hP.inter_of_left _
  let bP : ℝ := if h : (P ∩ Set.Ioi m).Nonempty then
    hPgt_fin.toFinset.min' (hPgt_fin.toFinset_nonempty.mpr h) else m + 1
  have hbP_gt : m < bP := by
    dsimp only [bP]
    split_ifs with h
    · exact (hPgt_fin.mem_toFinset.mp (Finset.min'_mem _ _)).2
    · exact lt_add_one m
  have hbP_disj : Disjoint (Set.Ioo m bP) P := Set.disjoint_left.mpr fun u hu huP ↦ by
    dsimp only [bP] at hu
    split_ifs at hu with h
    · have hle : hPgt_fin.toFinset.min' (hPgt_fin.toFinset_nonempty.mpr h) ≤ u :=
        Finset.min'_le _ _ (hPgt_fin.mem_toFinset.mpr ⟨huP, hu.1⟩)
      linarith [hu.2]
    · exact h ⟨u, huP, hu.1⟩
  let bI : Set ℝ → ℝ := fun I ↦
    if h : I ∈ ℐ then (exists_Ioo_dichotomy_of_isOpenIntervalOrRay (m := m) (hI I h)).choose
    else m + 1
  let Bfin : Finset ℝ := insert bP (hℐ.toFinset.image bI)
  let b : ℝ := Bfin.min' (Finset.insert_nonempty _ _)
  have hb_gt : m < b := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact hbP_gt
    · rcases Finset.mem_image.mp hr_img with ⟨I, hImem, rfl⟩
      have hI' : I ∈ ℐ := hℐ.mem_toFinset.mp hImem
      simpa only [bI, hI', ↓reduceDIte] using
        (exists_Ioo_dichotomy_of_isOpenIntervalOrRay (m := m) (hI I hI')).choose_spec.1
  have hb_le_bP : b ≤ bP := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hdisj_P : Disjoint (Set.Ioo m b) P :=
    hbP_disj.mono_left (Set.Ioo_subset_Ioo_right hb_le_bP)
  have hI_dich : ∀ I ∈ ℐ, Set.Ioo m b ⊆ I ∨ Disjoint (Set.Ioo m b) I := fun I hImem ↦ by
    have hle : b ≤ bI I := Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hℐ.mem_toFinset.mpr hImem)))
    have hsub : Set.Ioo m b ⊆ Set.Ioo m (bI I) := Set.Ioo_subset_Ioo_right hle
    have hspec :=
      (exists_Ioo_dichotomy_of_isOpenIntervalOrRay (m := m) (hI I hImem)).choose_spec.2
    have hbi_eq : bI I =
        (exists_Ioo_dichotomy_of_isOpenIntervalOrRay (m := m) (hI I hImem)).choose := by
      simp [bI, hImem]
    rw [← hbi_eq] at hspec
    exact hspec.imp (fun hs ↦ hsub.trans hs) (fun hd ↦ hd.mono_left hsub)
  obtain ⟨u, huS, hub⟩ := exists_lt_of_csInf_lt hS_ne hb_gt
  have hmu : m < u := lt_of_le_of_ne (csInf_le hS_bdd huS) fun heq ↦
    hnot_mem (by change u ∈ S at huS; rw [← heq] at huS; exact huS)
  have huIoo : u ∈ Set.Ioo m b := ⟨hmu, hub⟩
  have hu_not_P : u ∉ P := fun huP ↦ Set.disjoint_left.mp hdisj_P huIoo huP
  have hu_sU : u ∈ ⋃₀ ℐ := (hSeq ▸ huS).resolve_left hu_not_P
  obtain ⟨I, hImem, huI⟩ := hu_sU
  have hsubI : Set.Ioo m b ⊆ I :=
    (hI_dich I hImem).resolve_right fun hdisj ↦ Set.disjoint_left.mp hdisj huIoo huI
  exact ⟨b, hb_gt, hsubI.trans fun z hz ↦ hSeq.symm ▸ Or.inr ⟨I, hImem, hz⟩⟩

/-! ### Five-Case Canonical Definable Choice (`Fin.snoc`) -/

private lemma snoc_init_last_eq {n : ℕ} (z : Fin (n + 2) → ℝ) :
    Fin.snoc (Fin.init (Fin.init z)) (z (Fin.last (n + 1))) =
      z ∘ Fin.lastCases (Fin.last (n + 1)) (fun i : Fin n ↦ i.castSucc.castSucc) := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp
  · simp [Fin.init]

private lemma isDefinable_snoc_init_mem {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin (n + 1) → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {w : Fin (n + 2) → ℝ |
      Fin.snoc (Fin.init (Fin.init w)) (w (Fin.last (n + 1))) ∈ A} := by
  let σ : Fin (n + 1) → Fin (n + 2) :=
    Fin.lastCases (Fin.last (n + 1)) (fun i ↦ i.castSucc.castSucc)
  exact (hA.preimage_coord σ).of_eq
    (Set.ext fun w ↦ iff_of_eq (congrArg (· ∈ A) (snoc_init_last_eq w).symm))

private lemma snoc_init3_last_eq {n : ℕ} (w : Fin (n + 3) → ℝ) :
    Fin.snoc (Fin.init (Fin.init (Fin.init w))) (w (Fin.last (n + 2))) =
      w ∘ Fin.lastCases (Fin.last (n + 2)) (fun i : Fin n ↦ i.castSucc.castSucc.castSucc) := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp
  · simp [Fin.init]

private lemma isDefinable_snoc_init3_mem {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin (n + 1) → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {w : Fin (n + 3) → ℝ |
      Fin.snoc (Fin.init (Fin.init (Fin.init w))) (w (Fin.last (n + 2))) ∈ A} := by
  let σ : Fin (n + 1) → Fin (n + 3) :=
    Fin.lastCases (Fin.last (n + 2)) (fun i ↦ i.castSucc.castSucc.castSucc)
  exact (hA.preimage_coord σ).of_eq
    (Set.ext fun w ↦ iff_of_eq (congrArg (· ∈ A) (snoc_init3_last_eq w).symm))

/-- **One-dimensional definable choice** for any geometric o-minimal structure `D` on `ℝ`:
every `D`-definable relation `A ⊆ ℝ^(n+1)` admits a `D`-definable choice function
`f : (Fin n → ℝ) → ℝ` on its projection `{x | ∃ t, Fin.snoc x t ∈ A}`. -/
theorem exists_isDefinableFun_choice_snoc {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin (n + 1) → ℝ)} (hA : D.IsDefinable A) :
    ∃ f : (Fin n → ℝ) → ℝ,
      D.IsDefinableFun {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ A} f ∧
      ∀ x : Fin n → ℝ, (∃ t : ℝ, Fin.snoc x t ∈ A) → Fin.snoc x (f x) ∈ A := by
  classical
  let S : (Fin n → ℝ) → Set ℝ := fun x ↦ {t : ℝ | Fin.snoc x t ∈ A}
  let Udom : Set (Fin n → ℝ) := {x | ∃ t : ℝ, Fin.snoc x t ∈ A}
  have hUdom : D.IsDefinable Udom := hA.exists_snoc
  -- Case 1: `S x = Set.univ`
  let U₁ : Set (Fin n → ℝ) := {x | ∀ u : ℝ, Fin.snoc x u ∈ A}
  have hU₁ : D.IsDefinable U₁ := hA.forall_snoc
  let f₁ : (Fin n → ℝ) → ℝ := fun _ ↦ 0
  have hf₁ : D.IsDefinableFun U₁ f₁ := IsDefinableFun.const hU₁ 0
  -- Case 2: `S x ≠ Set.univ` and `∃ b₀, ∀ u < b₀, u ∈ S x`
  let H₂ : Set (Fin (n + 1) → ℝ) :=
    {z | ∀ u : ℝ, u < z (Fin.last n) → Fin.snoc (Fin.init z) u ∈ A}
  have hH₂ : D.IsDefinable H₂ := by
    refine ((IsDefinable.lt_coord D (Fin.last (n + 1)) (Fin.last n).castSucc).compl.union
      (isDefinable_snoc_init_mem hA)).forall_snoc.of_eq (Set.ext fun z ↦ ?_)
    simp only [H₂, mem_ofPred_eq, mem_union, mem_compl_iff, Fin.init_snoc, Fin.snoc_last,
      Fin.snoc_castSucc, imp_iff_not_or]
  let U₂ : Set (Fin n → ℝ) := U₁ᶜ ∩ {x | ∃ b₀ : ℝ, Fin.snoc x b₀ ∈ H₂}
  have hU₂ : D.IsDefinable U₂ := hU₁.compl.inter hH₂.exists_snoc
  let hB₂_bdd : ∀ x ∈ U₂, BddAbove {b : ℝ | Fin.snoc x b ∈ H₂} := fun x hx ↦ by
    have hnot_all : ¬ ∀ u : ℝ, Fin.snoc x u ∈ A := hx.1
    push Not at hnot_all
    obtain ⟨u₀, hu₀⟩ := hnot_all
    refine ⟨u₀, fun b hb ↦ le_of_not_gt fun hlt ↦ hu₀ ?_⟩
    have hbu := hb u₀ (by simpa only [Fin.snoc_last] using hlt)
    simpa only [Fin.init_snoc] using hbu
  let f₂ : (Fin n → ℝ) → ℝ := fun x ↦ sSup {b : ℝ | Fin.snoc x b ∈ H₂} - 1
  have hf₂ : D.IsDefinableFun U₂ f₂ := by
    have hlo : D.IsDefinable {z : Fin (n + 1) → ℝ |
        ∀ b : ℝ, b < z (Fin.last n) + 1 → Fin.snoc (Fin.init z) b ∈ H₂} := by
      have hlt : D.IsDefinable {w : Fin (n + 2) → ℝ |
          w (Fin.last (n + 1)) < w (Fin.last n).castSucc + 1} :=
        (IsDefinable.poly_le D (X (Fin.last n).castSucc + 1) (X (Fin.last (n + 1)))).compl.of_eq
          (by ext w; simp)
      refine (hlt.compl.union (isDefinable_snoc_init_mem hH₂)).forall_snoc.of_eq
        (Set.ext fun z ↦ ?_)
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.init_snoc, Fin.snoc_last,
        Fin.snoc_castSucc, imp_iff_not_or]
    have hhi : D.IsDefinable {z : Fin (n + 1) → ℝ |
        ∀ b : ℝ, z (Fin.last n) + 1 < b → Fin.snoc (Fin.init z) b ∉ H₂} := by
      have hlt : D.IsDefinable {w : Fin (n + 2) → ℝ |
          w (Fin.last n).castSucc + 1 < w (Fin.last (n + 1))} :=
        (IsDefinable.poly_le D (X (Fin.last (n + 1))) (X (Fin.last n).castSucc + 1)).compl.of_eq
          (by ext w; simp)
      refine (hlt.compl.union (isDefinable_snoc_init_mem hH₂).compl).forall_snoc.of_eq
        (Set.ext fun z ↦ ?_)
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.init_snoc, Fin.snoc_last,
        Fin.snoc_castSucc, imp_iff_not_or]
    refine ((hU₂.preimage_coord Fin.castSucc).inter (hlo.inter hhi)).of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_ofPred_eq]
    change (Fin.init z ∈ U₂ ∧ _ ∧ _) ↔ Fin.init z ∈ U₂ ∧ z (Fin.last n) = f₂ (Fin.init z)
    refine and_congr_right fun hx ↦ ?_
    let B : Set ℝ := {b : ℝ | Fin.snoc (Fin.init z) b ∈ H₂}
    have hB_ne : B.Nonempty := hx.2
    have hB_bdd : BddAbove B := hB₂_bdd (Fin.init z) hx
    have hB_down : ∀ b₁ b₂ : ℝ, b₁ ≤ b₂ → b₂ ∈ B → b₁ ∈ B := fun b₁ b₂ hle hb₂ u hu ↦ by
      have hlt : u < (Fin.snoc (Fin.init z) b₂) (Fin.last n) := by
        simpa only [Fin.snoc_last] using (show u < b₁ from by
          simpa only [Fin.snoc_last] using hu).trans_le hle
      simpa only [Fin.init_snoc] using hb₂ u hlt
    refine ⟨fun ⟨hl, hh⟩ ↦ eq_sub_of_add_eq (le_antisymm ?_ ?_), fun heq ↦ ?_⟩
    · refine le_of_not_gt fun hgt ↦ ?_
      obtain ⟨b, hsb, hbz⟩ := exists_between hgt
      have hbB : b ∈ B := hl b hbz
      exact absurd (le_csSup hB_bdd hbB) (not_le.mpr hsb)
    · refine csSup_le hB_ne fun b hbB ↦ le_of_not_gt fun hlt ↦ ?_
      exact hh b hlt hbB
    · have hs : z (Fin.last n) + 1 = sSup B := by rw [heq]; ring
      refine ⟨fun b hlt ↦ ?_, fun b hgt hbB ↦ ?_⟩
      · obtain ⟨b₁, hb₁, hbb₁⟩ := exists_lt_of_lt_csSup hB_ne (hs ▸ hlt)
        exact hB_down b b₁ hbb₁.le hb₁
      · exact absurd (le_csSup hB_bdd hbB) (not_le.mpr (hs ▸ hgt))
  -- Infimum helper on `Ubdd`
  let LB : Set (Fin (n + 1) → ℝ) :=
    {z | ∀ u : ℝ, Fin.snoc (Fin.init z) u ∈ A → z (Fin.last n) ≤ u}
  have hLB : D.IsDefinable LB := by
    refine ((isDefinable_snoc_init_mem hA).compl.union
      (IsDefinable.le_coord D (Fin.last n).castSucc (Fin.last (n + 1)))).forall_snoc.of_eq
        (Set.ext fun z ↦ ?_)
    simp only [LB, mem_ofPred_eq, mem_union, mem_compl_iff, Fin.init_snoc, Fin.snoc_last,
      Fin.snoc_castSucc, imp_iff_not_or]
  let Ubdd : Set (Fin n → ℝ) := Udom ∩ {x | ∃ y : ℝ, Fin.snoc x y ∈ LB}
  have hUbdd : D.IsDefinable Ubdd := hUdom.inter hLB.exists_snoc
  let infFun : (Fin n → ℝ) → ℝ := fun x ↦ sInf (S x)
  have hUbdd_bdd : ∀ x ∈ Ubdd, BddBelow (S x) := fun x hx ↦ by
    obtain ⟨y, hy⟩ := hx.2
    refine ⟨y, fun u hu ↦ ?_⟩
    have hyu := hy u (by simpa only [Fin.init_snoc] using (show Fin.snoc x u ∈ A from hu))
    simpa only [Fin.snoc_last] using hyu
  have hinfFun : D.IsDefinableFun Ubdd infFun := by
    have happrox : D.IsDefinable {z : Fin (n + 1) → ℝ |
        ∀ w : ℝ, z (Fin.last n) < w → ∃ u : ℝ, Fin.snoc (Fin.init z) u ∈ A ∧ u < w} := by
      have hex : D.IsDefinable {q : Fin (n + 2) → ℝ |
          ∃ u : ℝ, Fin.snoc (Fin.init (Fin.init q)) u ∈ A ∧ u < q (Fin.last (n + 1))} := by
        refine ((isDefinable_snoc_init3_mem hA).inter
          (IsDefinable.lt_coord D (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc)).exists_snoc.of_eq
            (Set.ext fun q ↦ ?_)
        simp only [mem_ofPred_eq, mem_inter_iff, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]
      refine ((IsDefinable.lt_coord D (Fin.last n).castSucc (Fin.last (n + 1))).compl.union
        hex).forall_snoc.of_eq (Set.ext fun z ↦ ?_)
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.init_snoc, Fin.snoc_last,
        Fin.snoc_castSucc, imp_iff_not_or]
    refine ((hUbdd.preimage_coord Fin.castSucc).inter (hLB.inter happrox)).of_eq
      (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_ofPred_eq]
    change (Fin.init z ∈ Ubdd ∧ _ ∧ _) ↔ Fin.init z ∈ Ubdd ∧ z (Fin.last n) = infFun (Fin.init z)
    refine and_congr_right fun hx ↦ ?_
    have hS_ne : (S (Fin.init z)).Nonempty := hx.1
    have hS_bdd : BddBelow (S (Fin.init z)) := hUbdd_bdd (Fin.init z) hx
    refine ⟨fun ⟨hlb, hex⟩ ↦ le_antisymm (le_csInf hS_ne fun u hu ↦ by
        have hle := hlb u (by
          simpa only [Fin.init_snoc] using (show Fin.snoc (Fin.init z) u ∈ A from hu))
        simpa only [Fin.snoc_last] using hle) ?_, fun heq ↦ ?_⟩
    · refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨u, huA, hult⟩ := hex _ hlt
      exact absurd (csInf_le hS_bdd huA) (not_le.mpr hult)
    · refine ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩
      · have hle : infFun (Fin.init z) ≤ u := csInf_le hS_bdd (show Fin.snoc (Fin.init z) u ∈ A by
          simpa only [Fin.init_snoc] using hu)
        simpa only [Fin.snoc_last, heq] using hle
      · exact exists_lt_of_csInf_lt hS_ne (by simpa only [heq] using hw)
  -- Case 3: `x ∈ Ubdd` and `infFun x ∈ S x`
  let Ginf : Set (Fin (n + 1) → ℝ) :=
    {z | Fin.init z ∈ Ubdd ∧ z (Fin.last n) = infFun (Fin.init z)}
  let U₃ : Set (Fin n → ℝ) := {x | ∃ y : ℝ, Fin.snoc x y ∈ (Ginf ∩ A)}
  have hU₃ : D.IsDefinable U₃ := (hinfFun.inter hA).exists_snoc
  have hU₃_eq : U₃ = {x ∈ Ubdd | infFun x ∈ S x} := by
    ext x
    simp only [U₃, Ginf, mem_ofPred_eq, mem_inter_iff, Fin.init_snoc, Fin.snoc_last, S]
    exact ⟨fun ⟨y, ⟨hxb, hy⟩, hyA⟩ ↦ ⟨hxb, hy ▸ hyA⟩,
      fun ⟨hxb, hinf⟩ ↦ ⟨infFun x, ⟨hxb, rfl⟩, hinf⟩⟩
  have hU₃_sub : U₃ ⊆ Ubdd := hU₃_eq ▸ fun _ h ↦ h.1
  have hf₃ : D.IsDefinableFun U₃ infFun := hinfFun.mono hU₃ hU₃_sub
  -- Case 4: `x ∈ Ubdd \ U₃` and `∀ u > infFun x, u ∈ S x`
  let H₄ : Set (Fin (n + 1) → ℝ) :=
    {z | ∀ u : ℝ, z (Fin.last n) < u → Fin.snoc (Fin.init z) u ∈ A}
  have hH₄ : D.IsDefinable H₄ := by
    refine ((IsDefinable.lt_coord D (Fin.last n).castSucc (Fin.last (n + 1))).compl.union
      (isDefinable_snoc_init_mem hA)).forall_snoc.of_eq (Set.ext fun z ↦ ?_)
    simp only [H₄, mem_ofPred_eq, mem_union, mem_compl_iff, Fin.init_snoc, Fin.snoc_last,
      Fin.snoc_castSucc, imp_iff_not_or]
  let U₄ : Set (Fin n → ℝ) := (Ubdd \ U₃) ∩ {x | ∃ y : ℝ, Fin.snoc x y ∈ (Ginf ∩ H₄)}
  have hU₄ : D.IsDefinable U₄ := (hUbdd.sdiff hU₃).inter (hinfFun.inter hH₄).exists_snoc
  have hU₄_eq : U₄ = {x ∈ Ubdd \ U₃ | ∀ u : ℝ, infFun x < u → u ∈ S x} := by
    ext x
    simp only [U₄, Ginf, mem_inter_iff, mem_ofPred_eq, H₄, Fin.init_snoc, Fin.snoc_last, S]
    exact ⟨fun ⟨hx, y, ⟨_, hy⟩, hall⟩ ↦ ⟨hx, fun u hu ↦ hall u (hy ▸ hu)⟩,
      fun ⟨hx, hall⟩ ↦ ⟨hx, infFun x, ⟨hx.1, rfl⟩, hall⟩⟩
  have hU₄_sub : U₄ ⊆ Ubdd := hU₄_eq ▸ fun _ h ↦ h.1.1
  let f₄ : (Fin n → ℝ) → ℝ := fun x ↦ infFun x + 1
  have hf₄ : D.IsDefinableFun U₄ f₄ := (hinfFun.mono hU₄ hU₄_sub).add (IsDefinableFun.const hU₄ 1)
  -- Case 5: `x ∈ (Ubdd \ U₃) \ U₄`
  let U₅ : Set (Fin n → ℝ) := (Ubdd \ U₃) \ U₄
  have hU₅ : D.IsDefinable U₅ := (hUbdd.sdiff hU₃).sdiff hU₄
  have hU₅_sub : U₅ ⊆ Ubdd := fun _ h ↦ h.1.1
  let P_inf : Set (Fin (n + 2) → ℝ) :=
    {w | Fin.init (Fin.init w) ∈ Ubdd ∧ w (Fin.last (n + 1)) = infFun (Fin.init (Fin.init w))}
  have hP_inf : D.IsDefinable P_inf := by
    let σ_inf : Fin (n + 1) → Fin (n + 2) :=
      Fin.lastCases (Fin.last (n + 1)) (fun i ↦ i.castSucc.castSucc)
    refine (hinfFun.preimage_coord σ_inf).of_eq (Set.ext fun w ↦ ?_)
    have hinit : Fin.init (w ∘ σ_inf) = Fin.init (Fin.init w) := by
      ext i; simp [σ_inf, Fin.init]
    have hlast : (w ∘ σ_inf) (Fin.last n) = w (Fin.last (n + 1)) := by simp [σ_inf]
    change (Fin.init (w ∘ σ_inf) ∈ Ubdd ∧ (w ∘ σ_inf) (Fin.last n) =
      infFun (Fin.init (w ∘ σ_inf))) ↔ _
    rw [hinit, hlast]; rfl
  let H₅ : Set (Fin (n + 1) → ℝ) := {z | ∃ y : ℝ,
    (Fin.init z ∈ Ubdd ∧ y = infFun (Fin.init z)) ∧ y < z (Fin.last n) ∧
      ∀ u : ℝ, y < u → u < z (Fin.last n) → Fin.snoc (Fin.init z) u ∈ A}
  have hH₅ : D.IsDefinable H₅ := by
    let Q₅ : Set (Fin (n + 2) → ℝ) :=
      {w | ∀ u : ℝ, w (Fin.last (n + 1)) < u → u < w (Fin.last n).castSucc →
        Fin.snoc (Fin.init (Fin.init w)) u ∈ A}
    have hQ₅ : D.IsDefinable Q₅ := by
      refine (((IsDefinable.lt_coord D (Fin.last (n + 1)).castSucc (Fin.last (n + 2))).compl.union
        ((IsDefinable.lt_coord D (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc).compl.union
          (isDefinable_snoc_init3_mem hA))).forall_snoc).of_eq (Set.ext fun w ↦ ?_)
      simp only [Q₅, mem_ofPred_eq, mem_union, mem_compl_iff, Fin.init_snoc, Fin.snoc_last,
        Fin.snoc_castSucc]
      exact forall_congr' fun _ ↦ by tauto
    refine (hP_inf.inter ((IsDefinable.lt_coord D (Fin.last (n + 1))
      (Fin.last n).castSucc).inter hQ₅)).exists_snoc.of_eq (Set.ext fun z ↦ ?_)
    simp only [H₅, P_inf, Q₅, mem_ofPred_eq, mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
      Fin.snoc_castSucc]
  let B₅ : (Fin n → ℝ) → Set ℝ := fun x ↦ {b : ℝ | Fin.snoc x b ∈ H₅}
  have hB₅_mem : ∀ x ∈ U₅, ∀ b : ℝ, b ∈ B₅ x ↔
      infFun x < b ∧ ∀ u ∈ Set.Ioo (infFun x) b, u ∈ S x := fun x hx b ↦ by
    simp only [B₅, H₅, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, Set.mem_Ioo, S]
    exact ⟨fun ⟨y, ⟨_, hy⟩, hyb, hall⟩ ↦ ⟨hy ▸ hyb, fun u ⟨hyu, hub⟩ ↦ hall u (hy ▸ hyu) hub⟩,
      fun ⟨hyb, hall⟩ ↦ ⟨infFun x, ⟨hx.1.1, rfl⟩, hyb, fun u hyu hub ↦ hall u ⟨hyu, hub⟩⟩⟩
  have hB₅_ne_bdd : ∀ x ∈ U₅, (B₅ x).Nonempty ∧ BddAbove (B₅ x) := fun x hx ↦ by
    have hS_fin := isFiniteUnionOfPointsAndIntervals_fiber_snoc hA x
    have hnot_mem : sInf (S x) ∉ S x := fun hmem ↦ hx.1.2 (hU₃_eq ▸ ⟨hx.1.1, hmem⟩)
    obtain ⟨b₀, hmb₀, hsub⟩ :=
      exists_Ioo_subset_of_isFiniteUnionOfPointsAndIntervals hS_fin hx.1.1.1
        (hUbdd_bdd x hx.1.1) hnot_mem
    have hb₀_mem : b₀ ∈ B₅ x := (hB₅_mem x hx b₀).mpr ⟨hmb₀, hsub⟩
    have hnot_all : ¬ ∀ u : ℝ, infFun x < u → u ∈ S x := fun hall ↦
      hx.2 (hU₄_eq ▸ ⟨hx.1, hall⟩)
    push Not at hnot_all
    obtain ⟨u₀, hmu₀, hu₀⟩ := hnot_all
    refine ⟨⟨b₀, hb₀_mem⟩, ⟨u₀, fun b hb ↦ le_of_not_gt fun hlt ↦ hu₀ ?_⟩⟩
    exact ((hB₅_mem x hx b).mp hb).2 u₀ ⟨hmu₀, hlt⟩
  let supB₅Fun : (Fin n → ℝ) → ℝ := fun x ↦ sSup (B₅ x)
  have hsupB₅Fun : D.IsDefinableFun U₅ supB₅Fun := by
    have hlt_inf : D.IsDefinable {z : Fin (n + 1) → ℝ |
        ∃ y : ℝ, (Fin.init z ∈ Ubdd ∧ y = infFun (Fin.init z)) ∧ y < z (Fin.last n)} := by
      refine (hP_inf.inter (IsDefinable.lt_coord D (Fin.last (n + 1))
        (Fin.last n).castSucc)).exists_snoc.of_eq (Set.ext fun z ↦ ?_)
      simp only [P_inf, mem_ofPred_eq, mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
        Fin.snoc_castSucc]
    have hlo : D.IsDefinable {z : Fin (n + 1) → ℝ |
        ∀ b : ℝ, (∃ y : ℝ, (Fin.init z ∈ Ubdd ∧ y = infFun (Fin.init z)) ∧ y < b) →
          b < z (Fin.last n) → Fin.snoc (Fin.init z) b ∈ H₅} := by
      let σ_hlt : Fin (n + 1) → Fin (n + 2) :=
        Fin.lastCases (Fin.last (n + 1)) (fun i ↦ i.castSucc.castSucc)
      refine ((hlt_inf.preimage_coord σ_hlt).compl.union
        ((IsDefinable.lt_coord D (Fin.last (n + 1)) (Fin.last n).castSucc).compl.union
          (isDefinable_snoc_init_mem hH₅))).forall_snoc.of_eq (Set.ext fun z ↦ ?_)
      have hcomp : ∀ b : ℝ, (Fin.snoc z b) ∘ σ_hlt = Fin.snoc (Fin.init z) b := fun b ↦ by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [σ_hlt]
        · simp [σ_hlt, Fin.init]
      refine forall_congr' fun b ↦ ?_
      simp only [mem_union, mem_compl_iff, mem_ofPred_eq, hcomp b, Fin.init_snoc, Fin.snoc_last,
        Fin.snoc_castSucc, or_iff_not_imp_left, not_not]
    have hhi : D.IsDefinable {z : Fin (n + 1) → ℝ |
        ∀ b : ℝ, z (Fin.last n) < b → Fin.snoc (Fin.init z) b ∉ H₅} := by
      refine ((IsDefinable.lt_coord D (Fin.last n).castSucc (Fin.last (n + 1))).compl.union
        (isDefinable_snoc_init_mem hH₅).compl).forall_snoc.of_eq (Set.ext fun z ↦ ?_)
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.init_snoc, Fin.snoc_last,
        Fin.snoc_castSucc, imp_iff_not_or]
    refine ((hU₅.preimage_coord Fin.castSucc).inter
      (hlt_inf.inter (hlo.inter hhi))).of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_ofPred_eq]
    change (Fin.init z ∈ U₅ ∧ _ ∧ _ ∧ _) ↔
      Fin.init z ∈ U₅ ∧ z (Fin.last n) = supB₅Fun (Fin.init z)
    refine and_congr_right fun hx ↦ ?_
    obtain ⟨hB_ne, hB_bdd⟩ := hB₅_ne_bdd (Fin.init z) hx
    have hinf_lt_sup : infFun (Fin.init z) < sSup (B₅ (Fin.init z)) := by
      obtain ⟨b₀, hb₀⟩ := hB_ne
      exact ((hB₅_mem (Fin.init z) hx b₀).mp hb₀).1.trans_le (le_csSup hB_bdd hb₀)
    refine ⟨fun ⟨⟨y, ⟨_, hy⟩, hyz⟩, hl, hh⟩ ↦ le_antisymm ?_ ?_, fun heq ↦ ?_⟩
    · refine le_of_not_gt fun hgt ↦ ?_
      have hmax_lt : max (infFun (Fin.init z)) (sSup (B₅ (Fin.init z))) < z (Fin.last n) :=
        max_lt (hy ▸ hyz) hgt
      obtain ⟨b, hmaxb, hbz⟩ := exists_between hmax_lt
      have hb_in : b ∈ B₅ (Fin.init z) := hl b ⟨infFun (Fin.init z), ⟨hx.1.1, rfl⟩,
        (le_max_left _ _).trans_lt hmaxb⟩ hbz
      exact absurd (le_csSup hB_bdd hb_in) (not_le.mpr ((le_max_right _ _).trans_lt hmaxb))
    · refine csSup_le hB_ne fun b hbB ↦ le_of_not_gt fun hlt ↦ hh b hlt hbB
    · refine ⟨⟨infFun (Fin.init z), ⟨hx.1.1, rfl⟩, heq.symm ▸ hinf_lt_sup⟩,
        fun b ⟨_, ⟨_, hy⟩, hyb⟩ hbz ↦ ?_, fun b hgt hbB ↦ ?_⟩
      · obtain ⟨b₁, hb₁, hbb₁⟩ := exists_lt_of_lt_csSup hB_ne (by simpa only [heq] using hbz)
        exact (hB₅_mem (Fin.init z) hx b).mpr ⟨hy ▸ hyb, fun u hu ↦
          ((hB₅_mem (Fin.init z) hx b₁).mp hb₁).2 u ⟨hu.1, hu.2.trans hbb₁⟩⟩
      · exact absurd (le_csSup hB_bdd hbB) (not_le.mpr (by simpa only [heq] using hgt))
  let f₅ : (Fin n → ℝ) → ℝ := fun x ↦ (infFun x + supB₅Fun x) / 2
  have hf₅ : D.IsDefinableFun U₅ f₅ :=
    ((hinfFun.mono hU₅ hU₅_sub).add hsupB₅Fun).div (IsDefinableFun.const hU₅ 2)
      (fun _ _ ↦ two_ne_zero)
  -- Disjointness of `Ubdd` from `U₁` and `U₂`, and domain equality
  have hUbdd_not_U₁ : ∀ x ∈ Ubdd, x ∉ U₁ := fun x hx hx1 ↦ by
    obtain ⟨y, hy⟩ := hx.2
    have hyu := hy (y - 1) (by simpa only [Fin.init_snoc] using hx1 (y - 1))
    change (Fin.snoc (α := fun _ ↦ ℝ) x y) (Fin.last n) ≤ y - 1 at hyu
    rw [Fin.snoc_last] at hyu
    linarith
  have hUbdd_not_U₂ : ∀ x ∈ Ubdd, x ∉ U₂ := fun x hx hx2 ↦ by
    obtain ⟨y, hy⟩ := hx.2
    obtain ⟨b₀, hb₀⟩ := hx2.2
    have hlt : min b₀ y - 1 < (Fin.snoc (α := fun _ ↦ ℝ) x b₀) (Fin.last n) := by
      rw [Fin.snoc_last]; linarith [min_le_left b₀ y]
    have hb_in : Fin.snoc x (min b₀ y - 1) ∈ A := by
      simpa only [Fin.init_snoc] using hb₀ (min b₀ y - 1) hlt
    have hyu := hy (min b₀ y - 1) (by simpa only [Fin.init_snoc] using hb_in)
    change (Fin.snoc (α := fun _ ↦ ℝ) x y) (Fin.last n) ≤ min b₀ y - 1 at hyu
    rw [Fin.snoc_last] at hyu
    linarith [min_le_right b₀ y]
  have hdom_eq : U₁ ∪ (U₂ ∪ (U₃ ∪ (U₄ ∪ U₅))) = Udom := by
    refine Subset.antisymm ?_ ?_
    · rintro x (hx1 | hx2 | hx3 | hx4 | hx5)
      · exact ⟨0, hx1 0⟩
      · obtain ⟨b₀, hb₀⟩ := hx2.2
        have hlt : b₀ - 1 < (Fin.snoc (α := fun _ ↦ ℝ) x b₀) (Fin.last n) := by
          rw [Fin.snoc_last]; exact sub_one_lt b₀
        exact ⟨b₀ - 1, by simpa only [Fin.init_snoc] using hb₀ (b₀ - 1) hlt⟩
      · exact (hU₃_sub hx3).1
      · exact (hU₄_sub hx4).1
      · exact (hU₅_sub hx5).1
    · intro x hx
      by_cases hx1 : x ∈ U₁
      · exact Or.inl hx1
      · by_cases hx2 : x ∈ U₂
        · exact Or.inr (Or.inl hx2)
        · have hnot_all : ¬ ∀ u : ℝ, u ∈ S x := hx1
          have hne_univ : S x ≠ Set.univ := fun heq ↦ hnot_all fun u ↦ heq ▸ trivial
          have hno_ray : ¬ ∃ b₀ : ℝ, ∀ u < b₀, u ∈ S x := fun ⟨b₀, hb₀⟩ ↦ hx2
            ⟨hx1, b₀, fun u hu ↦ by
              rw [Fin.init_snoc]; exact hb₀ u (by simpa only [Fin.snoc_last] using hu)⟩
          have hxb : x ∈ Ubdd := by
            obtain ⟨y, hy⟩ := bddBelow_of_isFiniteUnionOfPointsAndIntervals
              (isFiniteUnionOfPointsAndIntervals_fiber_snoc hA x) hne_univ hno_ray
            exact ⟨hx, y, fun u hu ↦ by
              rw [Fin.snoc_last]; exact hy (show Fin.snoc x u ∈ A by
                simpa only [Fin.init_snoc] using hu)⟩
          by_cases hx3 : x ∈ U₃
          · exact Or.inr (Or.inr (Or.inl hx3))
          · by_cases hx4 : x ∈ U₄
            · exact Or.inr (Or.inr (Or.inr (Or.inl hx4)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hxb, hx3⟩, hx4⟩)))
  -- Glue all five cases onto `Udom`
  let f : (Fin n → ℝ) → ℝ := fun x ↦
    if x ∈ U₁ then f₁ x
    else if x ∈ U₂ then f₂ x
    else if x ∈ U₃ then infFun x
    else if x ∈ U₄ then f₄ x
    else f₅ x
  have hf45 : D.IsDefinableFun (U₄ ∪ U₅) f :=
    hf₄.glue hf₅
      (fun x hx ↦ by
        have hx1 := hUbdd_not_U₁ x (hU₄_sub hx)
        have hx2 := hUbdd_not_U₂ x (hU₄_sub hx)
        have hx3 : x ∉ U₃ := (hU₄_eq ▸ hx).1.2
        simp [f, hx1, hx2, hx3, hx])
      (fun x hx ↦ by
        have hx1 := hUbdd_not_U₁ x (hU₅_sub hx.1)
        have hx2 := hUbdd_not_U₂ x (hU₅_sub hx.1)
        have hx3 : x ∉ U₃ := hx.1.1.2
        have hx4 : x ∉ U₄ := fun h ↦ hx.2 h
        simp [f, hx1, hx2, hx3, hx4])
  have hf345 : D.IsDefinableFun (U₃ ∪ (U₄ ∪ U₅)) f :=
    hf₃.glue hf45
      (fun x hx ↦ by
        have hx1 := hUbdd_not_U₁ x (hU₃_sub hx)
        have hx2 := hUbdd_not_U₂ x (hU₃_sub hx)
        simp [f, hx1, hx2, hx])
      (fun _ hx ↦ by simp)
  have hf2345 : D.IsDefinableFun (U₂ ∪ (U₃ ∪ (U₄ ∪ U₅))) f :=
    hf₂.glue hf345
      (fun x hx ↦ by
        have hx1 : x ∉ U₁ := hx.1
        simp [f, hx1, hx])
      (fun _ _ ↦ rfl)
  have hf12345 : D.IsDefinableFun Udom f :=
    hdom_eq ▸ hf₁.glue hf2345 (fun x hx ↦ by simp [f, hx]) (fun _ _ ↦ rfl)
  refine ⟨f, hf12345, fun x hx ↦ ?_⟩
  have hxcases : x ∈ U₁ ∨ x ∈ U₂ ∨ x ∈ U₃ ∨ x ∈ U₄ ∨ x ∈ U₅ := by
    have hx' : x ∈ U₁ ∪ (U₂ ∪ (U₃ ∪ (U₄ ∪ U₅))) := hdom_eq.symm ▸ hx
    simpa only [mem_union] using hx'
  rcases hxcases with hx1 | hx2 | hx3 | hx4 | hx5
  · simpa [f, hx1] using hx1 0
  · have hx1 : x ∉ U₁ := hx2.1
    obtain ⟨b₀, hb₀⟩ := hx2.2
    have hB_ne : ({b : ℝ | Fin.snoc x b ∈ H₂}).Nonempty := ⟨b₀, hb₀⟩
    have hlt : f₂ x < sSup {b : ℝ | Fin.snoc x b ∈ H₂} := sub_one_lt _
    obtain ⟨b, hb, hfb⟩ := exists_lt_of_lt_csSup hB_ne hlt
    have hmem_f₂ : Fin.snoc x (f₂ x) ∈ A := by
      simpa only [Fin.init_snoc] using hb (f₂ x) (by simpa only [Fin.snoc_last] using hfb)
    simpa [f, hx1, hx2] using hmem_f₂
  · have hx1 := hUbdd_not_U₁ x (hU₃_sub hx3)
    have hx2 := hUbdd_not_U₂ x (hU₃_sub hx3)
    simpa [f, hx1, hx2, hx3] using (hU₃_eq ▸ hx3).2
  · have hx1 := hUbdd_not_U₁ x (hU₄_sub hx4)
    have hx2 := hUbdd_not_U₂ x (hU₄_sub hx4)
    have hx3 : x ∉ U₃ := (hU₄_eq ▸ hx4).1.2
    simpa [f, hx1, hx2, hx3, hx4] using (hU₄_eq ▸ hx4).2 (infFun x + 1) (lt_add_one _)
  · have hx1 := hUbdd_not_U₁ x (hU₅_sub hx5)
    have hx2 := hUbdd_not_U₂ x (hU₅_sub hx5)
    have hx3 : x ∉ U₃ := hx5.1.2
    have hx4 : x ∉ U₄ := hx5.2
    have hB5_ne : (B₅ x).Nonempty := (hB₅_ne_bdd x hx5).1
    have hB5_bdd : BddAbove (B₅ x) := (hB₅_ne_bdd x hx5).2
    obtain ⟨b₀, hb₀⟩ := (hB₅_ne_bdd x hx5).1
    have hinf_lt : infFun x < supB₅Fun x :=
      ((hB₅_mem x hx5 b₀).mp hb₀).1.trans_le (le_csSup hB5_bdd hb₀)
    have hmid_lo : infFun x < f₅ x := by dsimp only [f₅]; linarith
    have hmid_hi : f₅ x < supB₅Fun x := by dsimp only [f₅]; linarith
    obtain ⟨b, hb, hfb⟩ := exists_lt_of_lt_csSup hB5_ne hmid_hi
    have hmem_f₅ : Fin.snoc x (f₅ x) ∈ A := ((hB₅_mem x hx5 b).mp hb).2 (f₅ x) ⟨hmid_lo, hfb⟩
    simpa [f, hx1, hx2, hx3, hx4] using hmem_f₅

/-! ### Multivariate Definable Choice and Curve Selection -/

/-- **Multivariate definable choice** for any geometric o-minimal structure `D` on `ℝ`:
every `D`-definable relation `A ⊆ ℝ^(n + m)` admits a `D`-definable map
`f : (Fin n → ℝ) → (Fin m → ℝ)` on `{x | ∃ y, Fin.append x y ∈ A}` with `Fin.append x (f x) ∈ A`. -/
theorem exists_isDefinableMap_choice {D : OMinimalStructure} {n m : ℕ}
    {A : Set (Fin (n + m) → ℝ)} (hA : D.IsDefinable A) :
    ∃ f : (Fin n → ℝ) → (Fin m → ℝ),
      D.IsDefinableMap {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ A} f ∧
      ∀ x : Fin n → ℝ, (∃ y : Fin m → ℝ, Fin.append x y ∈ A) → Fin.append x (f x) ∈ A := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ Fin.elim0, ⟨hA.exists_append, fun i ↦ i.elim0⟩, fun x ⟨y, hy⟩ ↦ ?_⟩
    rwa [Subsingleton.elim Fin.elim0 y]
  | succ m ih =>
    obtain ⟨g, hg_def, hg_mem⟩ := exists_isDefinableFun_choice_snoc (n := n + m) hA
    let B : Set (Fin (n + m) → ℝ) := {z | ∃ t : ℝ, Fin.snoc z t ∈ A}
    have hB : D.IsDefinable B := hA.exists_snoc
    obtain ⟨f₀, hf₀_def, hf₀_mem⟩ := ih hB
    let f : (Fin n → ℝ) → (Fin (m + 1) → ℝ) :=
      fun x ↦ Fin.snoc (f₀ x) (g (Fin.append x (f₀ x)))
    let U : Set (Fin n → ℝ) := {x | ∃ y : Fin (m + 1) → ℝ, Fin.append x y ∈ A}
    have hU_eq : U = {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ B} := by
      ext x
      simp only [U, B, mem_ofPred_eq]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨Fin.init y, y (Fin.last m), by
          rwa [← append_snoc, Fin.snoc_init_self]⟩,
        fun ⟨y, t, ht⟩ ↦ ⟨Fin.snoc y t, (append_snoc x y t).symm ▸ ht⟩⟩
    have hU : D.IsDefinable U := hA.exists_append
    have hf₀_U : ∀ j : Fin m, D.IsDefinableFun U (fun x ↦ f₀ x j) := fun j ↦ by
      have hcomp : D.IsDefinableFun {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ B}
          (fun x ↦ f₀ x j) := hf₀_def.2 j
      rw [← hU_eq] at hcomp
      exact hcomp
    let F : (Fin n → ℝ) → (Fin (n + m) → ℝ) := fun x ↦ Fin.append x (f₀ x)
    have hF_def : D.IsDefinableMap U F := by
      refine ⟨hU, fun k ↦ ?_⟩
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · exact (IsDefinableFun.proj hU i).congr fun x _ ↦ (Fin.append_left x (f₀ x) i).symm
      · exact (hf₀_U j).congr fun x _ ↦ (Fin.append_right x (f₀ x) j).symm
    have hF_maps : Set.MapsTo F U B := fun x hx ↦ by
      have hx' : x ∈ U := hx
      rw [hU_eq] at hx'
      exact hf₀_mem x hx'
    refine ⟨f, ⟨hU, fun j ↦ ?_⟩, fun x hx ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact (hg_def.comp_map hF_def hF_maps).congr fun x _ ↦ by
          change g (F x) = Fin.snoc (α := fun _ ↦ ℝ) (f₀ x) (g (Fin.append x (f₀ x))) (Fin.last m)
          rw [Fin.snoc_last]
      · exact (hf₀_U i).congr fun x _ ↦ by
          change f₀ x i = Fin.snoc (α := fun _ ↦ ℝ) (f₀ x) (g (Fin.append x (f₀ x))) i.castSucc
          rw [Fin.snoc_castSucc]
    · have happend_eq : Fin.append x (f x) = Fin.snoc (Fin.append x (f₀ x))
          (g (Fin.append x (f₀ x))) := append_snoc x (f₀ x) _
      rw [happend_eq]
      have hx' : x ∈ U := hx
      rw [hU_eq] at hx'
      exact hg_mem (Fin.append x (f₀ x)) (hf₀_mem x hx')

/-- **One-parameter definable curve selection** (`Fin.append` form, `n = 1`): from any
`D`-definable relation `A ⊆ ℝ^(1 + m)`, selects a `D`-definable curve `γ : ℝ → (Fin m → ℝ)` on
`{z : Fin 1 → ℝ | ∃ y, Fin.append z y ∈ A}`. -/
theorem exists_isDefinableMap_choice_fin_one {D : OMinimalStructure} {m : ℕ}
    {A : Set (Fin (1 + m) → ℝ)} (hA : D.IsDefinable A) :
    ∃ γ : ℝ → Fin m → ℝ,
      D.IsDefinableMap {z : Fin 1 → ℝ | ∃ y : Fin m → ℝ, Fin.append z y ∈ A}
        (fun z ↦ γ (z 0)) ∧
      ∀ t : ℝ, (∃ y : Fin m → ℝ, Fin.append ![t] y ∈ A) → Fin.append ![t] (γ t) ∈ A := by
  obtain ⟨f, hf_def, hf_mem⟩ := exists_isDefinableMap_choice (n := 1) (m := m) hA
  refine ⟨fun t ↦ f ![t], ⟨hf_def.1, fun i ↦ (hf_def.2 i).congr fun z _ ↦ ?_⟩,
    fun t ht ↦ hf_mem ![t] ht⟩
  have hz : ![z 0] = z := funext fun j ↦ by fin_cases j; rfl
  exact congrArg (fun u ↦ f u i) hz.symm

/-- **One-parameter definable curve selection** (`Fin.cons` form): from any `D`-definable
relation `A ⊆ ℝ^(m + 1)`, selects a `D`-definable curve `γ : ℝ → (Fin m → ℝ)` on
`{z : Fin 1 → ℝ | ∃ y, Fin.cons (z 0) y ∈ A}`. -/
theorem exists_isDefinableMap_choice_cons {D : OMinimalStructure} {m : ℕ}
    {A : Set (Fin (m + 1) → ℝ)} (hA : D.IsDefinable A) :
    ∃ γ : ℝ → Fin m → ℝ,
      D.IsDefinableMap {z : Fin 1 → ℝ | ∃ y : Fin m → ℝ, Fin.cons (z 0) y ∈ A}
        (fun z ↦ γ (z 0)) ∧
      ∀ t : ℝ, (∃ y : Fin m → ℝ, Fin.cons t y ∈ A) → Fin.cons t (γ t) ∈ A := by
  let e : Fin (m + 1) → Fin (1 + m) :=
    Fin.cons 0 (fun j ↦ Fin.natAdd 1 j)
  have he_append : ∀ (t : ℝ) (y : Fin m → ℝ),
      (Fin.append ![t] y) ∘ e = Fin.cons t y := fun t y ↦ by
    ext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · change Fin.append ![t] y (0 : Fin (1 + m)) = t
      rw [show (0 : Fin (1 + m)) = Fin.castAdd m 0 from rfl, Fin.append_left]
      rfl
    · simp [e, Fin.append_right]
  let A' : Set (Fin (1 + m) → ℝ) := {w | w ∘ e ∈ A}
  have hA' : D.IsDefinable A' := hA.preimage_coord e
  obtain ⟨γ, hγ_def, hγ_mem⟩ := exists_isDefinableMap_choice_fin_one hA'
  have hdom_eq : {z : Fin 1 → ℝ | ∃ y : Fin m → ℝ, Fin.append z y ∈ A'} =
      {z : Fin 1 → ℝ | ∃ y : Fin m → ℝ, Fin.cons (z 0) y ∈ A} := by
    ext z
    simp only [A', mem_ofPred_eq]
    have hz : z = ![z 0] := funext fun j ↦ by fin_cases j; rfl
    refine exists_congr fun y ↦ iff_of_eq (congrArg (· ∈ A) ?_)
    conv_lhs => rw [hz]
    exact he_append (z 0) y
  refine ⟨γ, ⟨hdom_eq ▸ hγ_def.1, fun i ↦ (hγ_def.2 i).of_eq (by rw [hdom_eq])⟩,
    fun t ht ↦ ?_⟩
  have ht' : ∃ y : Fin m → ℝ, Fin.append ![t] y ∈ A' := by
    obtain ⟨y, hy⟩ := ht
    exact ⟨y, by simpa only [A', mem_ofPred_eq, he_append] using hy⟩
  simpa only [A', mem_ofPred_eq, he_append] using hγ_mem t ht'

/-! ### Non-Vacuity Witness -/

/-- **Non-vacuity witness for definable choice:** in every geometric o-minimal structure `D` on
`ℝ`, the relation `{z : Fin 2 → ℝ | z 0 ^ 2 < z 1 ^ 2}` is definable with full domain `Set.univ`
and admits a globally definable selection function `f : (Fin 1 → ℝ) → ℝ` satisfying
`∀ x : ℝ, x ^ 2 < (f ![x]) ^ 2`. -/
theorem exists_isDefinableFun_choice_sq_lt_sq_witness (D : OMinimalStructure) :
    ∃ f : (Fin 1 → ℝ) → ℝ,
      D.IsDefinableFun Set.univ f ∧ ∀ x : ℝ, x ^ 2 < (f ![x]) ^ 2 := by
  let A : Set (Fin 2 → ℝ) := {z | z 0 ^ 2 < z 1 ^ 2}
  have hA : D.IsDefinable A :=
    (IsDefinable.poly_le D (X 1 ^ 2) (X 0 ^ 2)).compl.of_eq (by ext z; simp [A])
  obtain ⟨f, hf_def, hf_mem⟩ := exists_isDefinableFun_choice_snoc (D := D) (n := 1) hA
  have hdom : {x : Fin 1 → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ A} = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ⟨|x 0| + 1, ?_⟩
    simp only [A, mem_ofPred_eq]
    change (Fin.snoc (α := fun _ ↦ ℝ) x (|x 0| + 1)) (Fin.castSucc 0) ^ 2 <
      (Fin.snoc (α := fun _ ↦ ℝ) x (|x 0| + 1)) (Fin.last 1) ^ 2
    rw [Fin.snoc_castSucc, Fin.snoc_last]
    nlinarith [abs_nonneg (x 0), sq_abs (x 0)]
  refine ⟨f, hdom ▸ hf_def, fun x ↦ ?_⟩
  have hx : ∃ t : ℝ, Fin.snoc (![x] : Fin 1 → ℝ) t ∈ A := by
    rw [Set.eq_univ_iff_forall] at hdom
    exact hdom ![x]
  have hmem := hf_mem ![x] hx
  simp only [A, mem_ofPred_eq] at hmem
  change (Fin.snoc (α := fun _ ↦ ℝ) (![x] : Fin 1 → ℝ) (f ![x])) (Fin.castSucc 0) ^ 2 <
    (Fin.snoc (α := fun _ ↦ ℝ) (![x] : Fin 1 → ℝ) (f ![x])) (Fin.last 1) ^ 2 at hmem
  rwa [Fin.snoc_castSucc, Fin.snoc_last, Matrix.cons_val_zero] at hmem

end OMinimalStructure

end Real
