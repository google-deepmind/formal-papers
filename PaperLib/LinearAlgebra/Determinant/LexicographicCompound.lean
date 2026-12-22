module

public import PaperLib.LinearAlgebra.Determinant.Compound
public import TauCeti.LinearAlgebra.Matrix.Antitranspose

import PaperLib.LinearAlgebra.ExteriorPower.SylvesterFranke
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Lexicographic Compound Matrices and Order-Reversing Subset Complementation

This file equips fixed-cardinality subsets of `Fin n` with their canonical lexicographic enumeration
by `Fin (n.choose p)`, proves that subset complementation reverses lexicographic order (`Fin.rev`),
establishes explicit formulas for degree `1`, codimension `1`, and `(4, 2)` / `(4, 3)` enumerations,
develops the antidiagonal reversal matrix `Matrix.revMatrix` and antitranspose conjugation, and
constructs the order-`p` lexicographic compound matrix `Matrix.lexCompound` together with its
Binet–Cauchy functoriality, ring-homomorphism naturality, and Sylvester–Franke determinant law.

## Main declarations

* `Set.powersetCard.lexOrderEmb`, `Set.powersetCard.lexOrderEmb_lt_iff`,
  `Set.powersetCard.lexOrderEmb_le_iff`, `Set.powersetCard.lexFinChooseEquiv`,
  `Set.powersetCard.lexFinChooseEquiv_def`,
  `Set.powersetCard.ofFinEmbEquiv_symm_lexFinChooseEquiv_symm`,
  `Set.powersetCard.lexFinChooseEquiv_ofFinEmbEquiv`,
  `Set.powersetCard.lexOrderEmb_symm_ofFinEmbEquiv_symm`,
  `Set.powersetCard.lexOrderEmb_lexFinChooseEquiv`,
  `Set.powersetCard.lexFinChooseEquiv_ofFinEmbEquiv_symm`,
  `Set.powersetCard.orderEmbOfFin_lexFinChooseEquiv_symm`
* `Set.powersetCard.compl_lexFinChooseEquiv_symm`, `Set.powersetCard.lexOrderEmb_one`,
  `Set.powersetCard.lexFinChooseEquiv_symm_one`, `Set.powersetCard.lexFinChooseEquiv_symm_sub_one`,
  `Set.powersetCard.coe_lexOrderEmb_succ`, `Set.powersetCard.lexOrderEmb_sub_one_apply`,
  `Set.powersetCard.coe_lexOrderEmb_four_two_zero` ..
  `Set.powersetCard.coe_lexOrderEmb_four_three_three`
* `Matrix.revMatrix`, `Matrix.revMatrix_def`, `Matrix.revMatrix_apply`,
  `Matrix.transpose_revMatrix`, `Matrix.revMatrix_mul_apply`, `Matrix.mul_revMatrix_apply`,
  `Matrix.revMatrix_mul_self`, `Matrix.revMatrix_mul_transpose_mul_revMatrix`,
  `Matrix.det_revMatrix`
* `Matrix.lexCompound`, `Matrix.lexCompound_def`, `Matrix.lexCompound_apply`,
  `Matrix.lexCompoundPerm`, `Matrix.lexCompoundPerm_def`,
  `Matrix.lexCompound_eq_compound_submatrix`, `Matrix.lexCompound_one`, `Matrix.lexCompound_mul`,
  `Matrix.lexCompound_transpose`, `Matrix.lexCompound_smul`, `Matrix.map_lexCompound`,
  `Matrix.lexCompound_zero`, `Matrix.lexCompound_self`, `Matrix.det_lexCompound`,
  `Matrix.isUnit_lexCompound_iff`

## References

* Elisabeth Remm, *D\'eterminant d'une matrice carr\'ee*, arXiv:2406.03998 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Set.powersetCard

/-- Canonical lexicographic enumeration of strictly increasing maps `Fin p ↪o Fin n`. -/
noncomputable def lexOrderEmb (n p : ℕ) : Fin (n.choose p) ≃ (Fin p ↪o Fin n) :=
  have hcard : Fintype.card {f : Lex (Fin p → Fin n) // StrictMono (ofLex f)} = n.choose p := by
    let e : {f : Lex (Fin p → Fin n) // StrictMono (ofLex f)} ≃ (Fin p ↪o Fin n) :=
      ⟨fun x ↦ OrderEmbedding.ofStrictMono (ofLex x.val) x.property,
       fun f ↦ ⟨toLex (f : Fin p → Fin n), f.strictMono⟩,
       fun _ ↦ Subtype.ext rfl, fun f ↦ by ext; rfl⟩
    rw [Fintype.card_congr e, Fintype.card_congr Set.powersetCard.ofFinEmbEquiv,
      ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  (Fintype.orderIsoFinOfCardEq {f : Lex (Fin p → Fin n) // StrictMono (ofLex f)} hcard).toEquiv
    |>.trans ⟨fun x ↦ OrderEmbedding.ofStrictMono (ofLex x.val) x.property,
      fun f ↦ ⟨toLex (f : Fin p → Fin n), f.strictMono⟩,
      fun _ ↦ Subtype.ext rfl, fun f ↦ by ext; rfl⟩

/-- Strict lexicographic monotonicity of `Set.powersetCard.lexOrderEmb`. -/
theorem lexOrderEmb_lt_iff {n p : ℕ} {r₁ r₂ : Fin (n.choose p)} :
    r₁ < r₂ ↔
      toLex (lexOrderEmb n p r₁ : Fin p → Fin n) < toLex (lexOrderEmb n p r₂ : Fin p → Fin n) :=
  (Fintype.orderIsoFinOfCardEq {f : Lex (Fin p → Fin n) // StrictMono (ofLex f)} _).lt_iff_lt.symm

/-- Non-strict lexicographic monotonicity of `Set.powersetCard.lexOrderEmb`. -/
theorem lexOrderEmb_le_iff {n p : ℕ} {r₁ r₂ : Fin (n.choose p)} :
    r₁ ≤ r₂ ↔
      toLex (lexOrderEmb n p r₁ : Fin p → Fin n) ≤ toLex (lexOrderEmb n p r₂ : Fin p → Fin n) :=
  (Fintype.orderIsoFinOfCardEq {f : Lex (Fin p → Fin n) // StrictMono (ofLex f)} _).le_iff_le.symm

private lemma eq_lexOrderEmb_of_strictMono {n p : ℕ}
    (g : Fin (n.choose p) → {f : Lex (Fin p → Fin n) // StrictMono (ofLex f)})
    (hg : StrictMono g) (r : Fin (n.choose p)) :
    (lexOrderEmb n p r : Fin p → Fin n) = ofLex (g r).val := by
  let f : Fin (n.choose p) → {f : Lex (Fin p → Fin n) // StrictMono (ofLex f)} := fun q ↦
    ⟨toLex (lexOrderEmb n p q : Fin p → Fin n), (lexOrderEmb n p q).strictMono⟩
  have hf : StrictMono f := fun _ _ hab ↦ lexOrderEmb_lt_iff.mp hab
  have hbij_f : Function.Bijective f := ⟨hf.injective, fun x ↦
    ⟨(lexOrderEmb n p).symm (OrderEmbedding.ofStrictMono (ofLex x.val) x.property),
      Subtype.ext <| by
        change toLex (lexOrderEmb n p ((lexOrderEmb n p).symm _) : Fin p → Fin n) = x.val
        rw [Equiv.apply_symm_apply]; rfl⟩⟩
  have hcard := (Fintype.card_of_bijective hbij_f).symm.trans (Fintype.card_fin _)
  have hbij_g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg.injective, (Fintype.card_fin _).trans hcard.symm⟩
  have hiso : StrictMono.orderIsoOfSurjective f hf hbij_f.2 r =
      StrictMono.orderIsoOfSurjective g hg hbij_g.2 r :=
    congrArg (fun e : Fin (n.choose p) ≃o _ ↦ e r) (Subsingleton.elim _ _)
  exact congrArg (fun x : {f : Lex (Fin p → Fin n) // StrictMono (ofLex f)} ↦ ofLex x.val) hiso

/-- Canonical lexicographic equivalence `Set.powersetCard (Fin n) p ≃ Fin (n.choose p)`. -/
noncomputable def lexFinChooseEquiv (n p : ℕ) :
    Set.powersetCard (Fin n) p ≃ Fin (n.choose p) :=
  Set.powersetCard.ofFinEmbEquiv.symm.trans (lexOrderEmb n p).symm

/-- Definitional equation for `Set.powersetCard.lexFinChooseEquiv`. -/
theorem lexFinChooseEquiv_def (n p : ℕ) :
    lexFinChooseEquiv n p = Set.powersetCard.ofFinEmbEquiv.symm.trans (lexOrderEmb n p).symm := rfl

@[simp] theorem ofFinEmbEquiv_symm_lexFinChooseEquiv_symm (n p : ℕ) (r : Fin (n.choose p)) :
    ofFinEmbEquiv.symm ((lexFinChooseEquiv n p).symm r) = lexOrderEmb n p r := by
  simp [lexFinChooseEquiv]

@[simp] theorem lexFinChooseEquiv_ofFinEmbEquiv (n p : ℕ) (e : Fin p ↪o Fin n) :
    lexFinChooseEquiv n p (ofFinEmbEquiv e) = (lexOrderEmb n p).symm e := by
  simp [lexFinChooseEquiv]

/-- Compatibility of `(lexOrderEmb n p).symm` and `ofFinEmbEquiv.symm` with `lexFinChooseEquiv`. -/
theorem lexOrderEmb_symm_ofFinEmbEquiv_symm (n p : ℕ) (s : Set.powersetCard (Fin n) p) :
    (lexOrderEmb n p).symm (ofFinEmbEquiv.symm s) = lexFinChooseEquiv n p s := rfl

@[simp] theorem lexOrderEmb_lexFinChooseEquiv (n p : ℕ) (s : Set.powersetCard (Fin n) p) :
    lexOrderEmb n p (lexFinChooseEquiv n p s) = ofFinEmbEquiv.symm s :=
  Equiv.apply_symm_apply (lexOrderEmb n p) (ofFinEmbEquiv.symm s)

/-- Evaluating `(lexFinChooseEquiv n p).symm r` equals `ofFinEmbEquiv (lexOrderEmb n p r)`. -/
theorem lexFinChooseEquiv_ofFinEmbEquiv_symm (n p : ℕ) (r : Fin (n.choose p)) :
    (lexFinChooseEquiv n p).symm r = ofFinEmbEquiv (lexOrderEmb n p r) := rfl

/-- Increasing enumeration of `(lexFinChooseEquiv n p).symm r` equals `lexOrderEmb n p r`. -/
theorem orderEmbOfFin_lexFinChooseEquiv_symm (n p : ℕ) (r : Fin (n.choose p)) :
    ((lexFinChooseEquiv n p).symm r).val.orderEmbOfFin
      (Set.powersetCard.card_eq ((lexFinChooseEquiv n p).symm r)) = lexOrderEmb n p r :=
  ofFinEmbEquiv_symm_lexFinChooseEquiv_symm n p r

private lemma card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] (S : Finset α)
    {m : ℕ} (hS : S.card = m) (q : Fin m) :
    (S.filter (· < S.orderEmbOfFin hS q)).card = (q : ℕ) := by
  have hmap : (Finset.Iio q).map (S.orderEmbOfFin hS).toEmbedding =
      S.filter (· < S.orderEmbOfFin hS q) := by
    ext z; simp only [Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding,
      Finset.mem_filter]
    exact ⟨fun ⟨a, ha, hza⟩ ↦ hza ▸ ⟨Finset.orderEmbOfFin_mem S hS a,
        (S.orderEmbOfFin hS).strictMono ha⟩, fun ⟨hzS, hlt⟩ ↦ by
      obtain ⟨a, rfl⟩ : z ∈ Set.range (S.orderEmbOfFin hS) := by rwa [Finset.range_orderEmbOfFin]
      exact ⟨a, (S.orderEmbOfFin hS).lt_iff_lt.mp hlt, rfl⟩⟩
  rw [← hmap, Finset.card_map, Fin.card_Iio]

private lemma toLex_compl_lt_of_lt {n p : ℕ}
    (hnp : (n - p) + p = Fintype.card (Fin n)) {s t : Set.powersetCard (Fin n) p}
    (hlt : toLex (ofFinEmbEquiv.symm s : Fin p → Fin n) <
      toLex (ofFinEmbEquiv.symm t : Fin p → Fin n)) :
    toLex (ofFinEmbEquiv.symm (compl hnp t) : Fin (n - p) → Fin n) <
      toLex (ofFinEmbEquiv.symm (compl hnp s) : Fin (n - p) → Fin n) := by
  obtain ⟨i, hprev, hi⟩ := hlt
  set es := ofFinEmbEquiv.symm s; set et := ofFinEmbEquiv.symm t
  have hprev' (q : Fin p) (hqi : q < i) : es q = et q := hprev q hqi
  have hi' : es i < et i := hi
  set x : Fin n := es i
  have hxs : x ∈ s.val := Finset.orderEmbOfFin_mem s.val s.prop i
  have ht_lt_of_le {y : Fin n} (hyt : y ∈ t.val) (hyx : y ≤ x) :
      ∃ q : Fin p, q < i ∧ es q = y := by
    obtain ⟨q, rfl⟩ : y ∈ Set.range et := by rwa [mem_range_ofFinEmbEquiv_symm_iff_mem]
    have hqi : q < i := by
      by_contra! hiq; exact lt_irrefl x (lt_of_lt_of_le (lt_of_lt_of_le hi' (et.monotone hiq)) hyx)
    exact ⟨q, hqi, hprev' q hqi⟩
  have hx_not_t : x ∉ t.val := fun hxt ↦ by
    obtain ⟨q, hqi, hqx⟩ := ht_lt_of_le hxt le_rfl; exact hqi.ne (es.injective hqx)
  have hiff_compl {y : Fin n} (hyx : y < x) :
      y ∈ (compl hnp s).val ↔ y ∈ (compl hnp t).val := by
    simp only [coe_compl, Finset.mem_compl]; refine not_congr ⟨fun hys ↦ ?_, fun hyt ↦ ?_⟩
    · obtain ⟨q, rfl⟩ : y ∈ Set.range es := by rwa [mem_range_ofFinEmbEquiv_symm_iff_mem]
      rw [hprev' q (es.lt_iff_lt.mp hyx)]; exact Finset.orderEmbOfFin_mem t.val t.prop q
    · obtain ⟨q, _, rfl⟩ := ht_lt_of_le hyt hyx.le; exact Finset.orderEmbOfFin_mem s.val s.prop q
  set esc := ofFinEmbEquiv.symm (compl hnp s); set etc := ofFinEmbEquiv.symm (compl hnp t)
  have hx_not_sc : x ∉ (compl hnp s).val := by simp [hxs]
  obtain ⟨k, hkx⟩ : x ∈ Set.range etc := by
    rw [mem_range_ofFinEmbEquiv_symm_iff_mem]; exact Finset.mem_compl.mpr hx_not_t
  have hfilter_eq {y : Fin n} (hyx : y ≤ x) :
      (compl hnp s).val.filter (· < y) = (compl hnp t).val.filter (· < y) := by
    ext z; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hz, hzy⟩ ↦ ⟨(hiff_compl (hzy.trans_le hyx)).mp hz, hzy⟩,
      fun ⟨hz, hzy⟩ ↦ ⟨(hiff_compl (hzy.trans_le hyx)).mpr hz, hzy⟩⟩
  refine ⟨k, fun j hjk ↦ ?_, ?_⟩
  · change etc j = esc j; have hj_lt_x : etc j < x := hkx ▸ etc.strictMono hjk
    obtain ⟨j', hj'⟩ : etc j ∈ Set.range esc := by
      rw [mem_range_ofFinEmbEquiv_symm_iff_mem]
      exact (hiff_compl hj_lt_x).mpr (Finset.orderEmbOfFin_mem _ _ j)
    have hcard_eq : (j' : ℕ) = (j : ℕ) := by
      rw [← card_filter_lt_orderEmbOfFin (compl hnp s).val (compl hnp s).prop j',
        ← card_filter_lt_orderEmbOfFin (compl hnp t).val (compl hnp t).prop j]
      change ((compl hnp s).val.filter (· < esc j')).card =
        ((compl hnp t).val.filter (· < etc j)).card
      rw [hj', hfilter_eq hj_lt_x.le]
    rw [← hj', Fin.ext hcard_eq]
  · change etc k < esc k; rw [hkx]; by_contra! hle
    have hlt_x : esc k < x := lt_of_le_of_ne hle fun heq ↦
      hx_not_sc (heq ▸ Finset.orderEmbOfFin_mem _ _ k)
    obtain ⟨k', hk'⟩ : esc k ∈ Set.range etc := by
      rw [mem_range_ofFinEmbEquiv_symm_iff_mem]
      exact (hiff_compl hlt_x).mp (Finset.orderEmbOfFin_mem _ _ k)
    have hcard_eq : (k' : ℕ) = (k : ℕ) := by
      rw [← card_filter_lt_orderEmbOfFin (compl hnp t).val (compl hnp t).prop k',
        ← card_filter_lt_orderEmbOfFin (compl hnp s).val (compl hnp s).prop k]
      change ((compl hnp t).val.filter (· < etc k')).card =
        ((compl hnp s).val.filter (· < esc k)).card
      rw [hk', hfilter_eq hlt_x.le]
    exact hlt_x.ne ((by rw [← hk', Fin.ext hcard_eq] : etc k = esc k).symm.trans hkx)

/-- **Order-reversing complementation.** Complementing the `r`-th `p`-subset in lexicographic order
yields the `r.rev`-th `(n - p)`-subset in lexicographic order. -/
theorem compl_lexFinChooseEquiv_symm {n p : ℕ} (hp : p ≤ n)
    (hnp : (n - p) + p = Fintype.card (Fin n)) (r : Fin (n.choose p)) :
    compl hnp ((lexFinChooseEquiv n p).symm r) =
      (lexFinChooseEquiv n (n - p)).symm (Fin.cast (Nat.choose_symm hp).symm r.rev) := by
  let φ : Fin (n.choose p) ≃ Fin (n.choose (n - p)) :=
    (lexFinChooseEquiv n p).symm.trans ((compl hnp).trans (lexFinChooseEquiv n (n - p)))
  have hanti : StrictAnti φ := fun r₁ r₂ hr ↦ by
    rw [lexOrderEmb_lt_iff] at hr ⊢
    have hr' : toLex (ofFinEmbEquiv.symm ((lexFinChooseEquiv n p).symm r₁) : Fin p → Fin n) <
        toLex (ofFinEmbEquiv.symm ((lexFinChooseEquiv n p).symm r₂) : Fin p → Fin n) := by
      rwa [ofFinEmbEquiv_symm_lexFinChooseEquiv_symm, ofFinEmbEquiv_symm_lexFinChooseEquiv_symm]
    simpa [φ] using toLex_compl_lt_of_lt hnp hr'
  let iso₁ := StrictMono.orderIsoOfSurjective (φ ∘ OrderDual.ofDual)
    (fun _ _ hab ↦ hanti hab) (φ.surjective.comp OrderDual.ofDual.surjective)
  let iso₂ := Fin.revOrderIso.trans (Fin.castOrderIso (Nat.choose_symm hp).symm)
  have hφ : φ r = Fin.cast (Nat.choose_symm hp).symm r.rev :=
    congrArg (· (OrderDual.toDual r)) (Subsingleton.elim iso₁ iso₂)
  exact (lexFinChooseEquiv n (n - p)).injective (by simpa [φ] using hφ)

/-- In degree `1`, `lexOrderEmb n 1 r 0 = Fin.cast (Nat.choose_one_right n) r`. -/
@[simp] theorem lexOrderEmb_one {n : ℕ} (r : Fin (n.choose 1)) :
    lexOrderEmb n 1 r 0 = Fin.cast (Nat.choose_one_right n) r := by
  let g : Fin (n.choose 1) → {f : Lex (Fin 1 → Fin n) // StrictMono (ofLex f)} := fun q ↦
    ⟨toLex (fun _ ↦ Fin.cast (Nat.choose_one_right n) q), Subsingleton.strictMono _⟩
  have hg : StrictMono g := fun _ _ hq ↦
    ⟨0, fun j hj ↦ False.elim (Nat.not_lt_zero j.val hj), by simpa [g] using hq⟩
  exact congrFun (eq_lexOrderEmb_of_strictMono g hg r) 0

/-- In degree `1`, `(lexFinChooseEquiv n 1).symm r` is `{Fin.cast (Nat.choose_one_right n) r}`. -/
@[simp] theorem lexFinChooseEquiv_symm_one {n : ℕ} (r : Fin (n.choose 1)) :
    ((lexFinChooseEquiv n 1).symm r).val = {Fin.cast (Nat.choose_one_right n) r} := by
  ext x; rw [lexFinChooseEquiv_ofFinEmbEquiv_symm, ofFinEmbEquiv_apply, val_ofFinEmb]
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_one,
    RelEmbedding.coe_toEmbedding, lexOrderEmb_one, Finset.mem_singleton]; exact eq_comm

/-- In codimension one (`1 ≤ n`), `(lexFinChooseEquiv n (n - 1)).symm r` is
`{(Fin.cast h r).rev}ᶜ`. -/
theorem lexFinChooseEquiv_symm_sub_one {n : ℕ} (hn : 1 ≤ n) (h : n.choose (n - 1) = n)
    (r : Fin (n.choose (n - 1))) :
    ((lexFinChooseEquiv n (n - 1)).symm r).val = {(Fin.cast h r).rev}ᶜ := by
  have hnp : (n - 1) + 1 = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact Nat.sub_add_cancel hn
  let q : Fin (n.choose 1) := Fin.cast (Nat.choose_one_right n).symm (Fin.cast h r).rev
  have hcomp := compl_lexFinChooseEquiv_symm hn hnp q
  have hq_cast : Fin.cast (Nat.choose_symm hn).symm q.rev = r := by ext; simp [q, Fin.rev]; omega
  rw [hq_cast] at hcomp; rw [← hcomp, coe_compl, lexFinChooseEquiv_symm_one]; simp [q]

/-- On `Fin (m + 1)` in codimension one, `lexOrderEmb (m + 1) m r` equals
`((Fin.cast h r).rev).succAbove`. -/
theorem coe_lexOrderEmb_succ {m : ℕ} (h : (m + 1).choose m = m + 1)
    (r : Fin ((m + 1).choose m)) :
    (lexOrderEmb (m + 1) m r : Fin m → Fin (m + 1)) = ((Fin.cast h r).rev).succAbove := by
  rw [← orderEmbOfFin_lexFinChooseEquiv_symm]
  have hval : ((lexFinChooseEquiv (m + 1) m).symm r).val = {(Fin.cast h r).rev}ᶜ :=
    lexFinChooseEquiv_symm_sub_one (Nat.succ_pos m) h r
  exact (Finset.orderEmbOfFin_unique (Set.powersetCard.card_eq _)
    (fun i ↦ by rw [hval]; simp [Fin.succAbove_ne]) (Fin.strictMono_succAbove _)).symm

/-- Pointwise `succAbove` evaluation of `lexOrderEmb n (n - 1) r` for `1 ≤ n`. -/
theorem lexOrderEmb_sub_one_apply {n : ℕ} (hn : 1 ≤ n) (h : n.choose (n - 1) = n)
    (r : Fin (n.choose (n - 1))) (i : Fin (n - 1)) :
    lexOrderEmb n (n - 1) r i = Fin.cast (Nat.sub_add_cancel hn)
      ((Fin.cast (Nat.sub_add_cancel hn).symm (Fin.cast h r).rev).succAbove i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  simpa using congrFun (coe_lexOrderEmb_succ h r) i

private def fourTwoTuple :
    Fin (Nat.choose 4 2) → {f : Lex (Fin 2 → Fin 4) // StrictMono (ofLex f)} :=
  ![⟨toLex ![0, 1], by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; decide⟩,
    ⟨toLex ![0, 2], by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; decide⟩,
    ⟨toLex ![0, 3], by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; decide⟩,
    ⟨toLex ![1, 2], by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; decide⟩,
    ⟨toLex ![1, 3], by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; decide⟩,
    ⟨toLex ![2, 3], by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; decide⟩] ∘
    Fin.cast (by decide : Nat.choose 4 2 = 6)

private lemma strictMono_fourTwoTuple : StrictMono fourTwoTuple := by
  have hstep : StrictMono (fourTwoTuple ∘ Fin.cast (by decide : 6 = Nat.choose 4 2)) := by
    rw [Fin.strictMono_iff_lt_succ]; intro r; fin_cases r
    · exact ⟨1, fun j hj ↦ by fin_cases j <;> simp at hj ⊢; rfl, by decide⟩
    · exact ⟨1, fun j hj ↦ by fin_cases j <;> simp at hj ⊢; rfl, by decide⟩
    · exact ⟨0, fun j hj ↦ False.elim (Nat.not_lt_zero j.val hj), by decide⟩
    · exact ⟨1, fun j hj ↦ by fin_cases j <;> simp at hj ⊢; rfl, by decide⟩
    · exact ⟨0, fun j hj ↦ False.elim (Nat.not_lt_zero j.val hj), by decide⟩
  exact fun _ _ hab ↦ hstep (Fin.cast_lt_cast (by decide : Nat.choose 4 2 = 6) |>.mpr hab)

@[simp] theorem coe_lexOrderEmb_four_two_zero :
    (lexOrderEmb 4 2 ⟨0, by decide⟩ : Fin 2 → Fin 4) = ![0, 1] := by
  rw [eq_lexOrderEmb_of_strictMono fourTwoTuple strictMono_fourTwoTuple]; rfl

@[simp] theorem coe_lexOrderEmb_four_two_one :
    (lexOrderEmb 4 2 ⟨1, by decide⟩ : Fin 2 → Fin 4) = ![0, 2] := by
  rw [eq_lexOrderEmb_of_strictMono fourTwoTuple strictMono_fourTwoTuple]; rfl

@[simp] theorem coe_lexOrderEmb_four_two_two :
    (lexOrderEmb 4 2 ⟨2, by decide⟩ : Fin 2 → Fin 4) = ![0, 3] := by
  rw [eq_lexOrderEmb_of_strictMono fourTwoTuple strictMono_fourTwoTuple]; rfl

@[simp] theorem coe_lexOrderEmb_four_two_three :
    (lexOrderEmb 4 2 ⟨3, by decide⟩ : Fin 2 → Fin 4) = ![1, 2] := by
  rw [eq_lexOrderEmb_of_strictMono fourTwoTuple strictMono_fourTwoTuple]; rfl

@[simp] theorem coe_lexOrderEmb_four_two_four :
    (lexOrderEmb 4 2 ⟨4, by decide⟩ : Fin 2 → Fin 4) = ![1, 3] := by
  rw [eq_lexOrderEmb_of_strictMono fourTwoTuple strictMono_fourTwoTuple]; rfl

@[simp] theorem coe_lexOrderEmb_four_two_five :
    (lexOrderEmb 4 2 ⟨5, by decide⟩ : Fin 2 → Fin 4) = ![2, 3] := by
  rw [eq_lexOrderEmb_of_strictMono fourTwoTuple strictMono_fourTwoTuple]; rfl

@[simp] theorem coe_lexOrderEmb_four_three_zero :
    (lexOrderEmb 4 3 ⟨0, by decide⟩ : Fin 3 → Fin 4) = ![0, 1, 2] := by
  rw [coe_lexOrderEmb_succ (m := 3) (by decide) ⟨0, by decide⟩]; ext i; fin_cases i <;> rfl

@[simp] theorem coe_lexOrderEmb_four_three_one :
    (lexOrderEmb 4 3 ⟨1, by decide⟩ : Fin 3 → Fin 4) = ![0, 1, 3] := by
  rw [coe_lexOrderEmb_succ (m := 3) (by decide) ⟨1, by decide⟩]; ext i; fin_cases i <;> rfl

@[simp] theorem coe_lexOrderEmb_four_three_two :
    (lexOrderEmb 4 3 ⟨2, by decide⟩ : Fin 3 → Fin 4) = ![0, 2, 3] := by
  rw [coe_lexOrderEmb_succ (m := 3) (by decide) ⟨2, by decide⟩]; ext i; fin_cases i <;> rfl

@[simp] theorem coe_lexOrderEmb_four_three_three :
    (lexOrderEmb 4 3 ⟨3, by decide⟩ : Fin 3 → Fin 4) = ![1, 2, 3] := by
  rw [coe_lexOrderEmb_succ (m := 3) (by decide) ⟨3, by decide⟩]; ext i; fin_cases i <;> rfl

end Set.powersetCard

namespace Matrix

section RevMatrix

/-- Antidiagonal reversal matrix `(1 : Matrix (Fin m) (Fin m) R).submatrix Fin.rev id`. -/
def revMatrix (m : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin m) (Fin m) R :=
  (1 : Matrix (Fin m) (Fin m) R).submatrix Fin.rev id

/-- Definitional equation for `Matrix.revMatrix`. -/
theorem revMatrix_def (m : ℕ) (R : Type*) [Zero R] [One R] :
    revMatrix m R = (1 : Matrix (Fin m) (Fin m) R).submatrix Fin.rev id := rfl

@[simp, grind =] theorem revMatrix_apply {m : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin m) :
    revMatrix m R i j = if i.rev = j then 1 else 0 := Matrix.one_apply (i := i.rev) (j := j)

/-- `revMatrix` is symmetric under transposition. -/
@[simp] theorem transpose_revMatrix (m : ℕ) (R : Type*) [Zero R] [One R] :
    (revMatrix m R)ᵀ = revMatrix m R := by
  ext i j; rw [transpose_apply, revMatrix_apply, revMatrix_apply]
  by_cases h : j.rev = i
  · have h' : i.rev = j := by rw [← h, Fin.rev_rev]
    rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc h),
      ite_eq_left_iff.mpr fun hc ↦ False.elim (hc h')]
  · have h' : i.rev ≠ j := fun heq ↦ h (by rw [← heq, Fin.rev_rev])
    rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (h hc),
      ite_eq_right_iff.mpr fun hc ↦ False.elim (h' hc)]

@[simp] theorem revMatrix_mul_apply {m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (revMatrix m R * A) i j = A i.rev j := by simp [Matrix.mul_apply]

@[simp] theorem mul_revMatrix_apply {m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (A * revMatrix n R) i j = A i j.rev := by simp [Matrix.mul_apply, Fin.rev_eq_iff]

/-- `revMatrix m R` is an involution (`revMatrix^2 = 1`). -/
@[simp] theorem revMatrix_mul_self (m : ℕ) (R : Type*) [Semiring R] :
    revMatrix m R * revMatrix m R = 1 := by
  ext i j; rw [revMatrix_mul_apply, revMatrix_apply, Fin.rev_rev]
  exact (Matrix.one_apply (i := i) (j := j)).symm

/-- Conjugating `Aᵀ` by `revMatrix m R` yields `A.antitranspose`. -/
theorem revMatrix_mul_transpose_mul_revMatrix {m : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin m) R) : revMatrix m R * Aᵀ * revMatrix m R = A.antitranspose := by
  ext i j; simp

/-- Over any commutative ring `R`, `(revMatrix m R).det = (-1 : R) ^ m.choose 2`. -/
theorem det_revMatrix (m : ℕ) (R : Type*) [CommRing R] :
    (revMatrix m R).det = (-1 : R) ^ m.choose 2 := by
  have hperm : revMatrix m R = (1 : Matrix (Fin m) (Fin m) R).submatrix Fin.revPerm id := rfl
  rw [hperm, det_permute, Fin.sign_revPerm, det_one, mul_one]; simp

end RevMatrix

section LexCompound

variable {R : Type*} [CommRing R]

/-- The order-`p` lexicographic compound matrix of `A : Matrix (Fin m) (Fin n) R`. -/
noncomputable def lexCompound (p : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin (m.choose p)) (Fin (n.choose p)) R :=
  Matrix.of fun r c ↦
    (A.submatrix (Set.powersetCard.lexOrderEmb m p r) (Set.powersetCard.lexOrderEmb n p c)).det

/-- Definitional equation for `Matrix.lexCompound`. -/
theorem lexCompound_def (p : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    lexCompound p A = Matrix.of fun r c ↦
      (A.submatrix (Set.powersetCard.lexOrderEmb m p r)
        (Set.powersetCard.lexOrderEmb n p c)).det := rfl

@[simp, grind =] theorem lexCompound_apply (p : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (r : Fin (m.choose p)) (c : Fin (n.choose p)) :
    lexCompound p A r c =
      (A.submatrix (Set.powersetCard.lexOrderEmb m p r)
        (Set.powersetCard.lexOrderEmb n p c)).det := rfl

/-- Canonical permutation translating `lexFinChooseEquiv` into `finChooseEquiv`. -/
noncomputable def lexCompoundPerm (m p : ℕ) : Equiv.Perm (Fin (m.choose p)) :=
  (Set.powersetCard.lexFinChooseEquiv m p).symm.trans (Set.powersetCard.finChooseEquiv m p)

/-- Definitional equation for `Matrix.lexCompoundPerm`. -/
theorem lexCompoundPerm_def (m p : ℕ) :
    lexCompoundPerm m p =
      (Set.powersetCard.lexFinChooseEquiv m p).symm.trans (Set.powersetCard.finChooseEquiv m p) :=
  rfl

/-- `lexCompound p A` equals `A.compound p` reindexed along `(lexFinChooseEquiv · p).symm`. -/
theorem lexCompound_eq_compound_submatrix (p : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    lexCompound p A = (A.compound p).submatrix
      (Set.powersetCard.lexFinChooseEquiv m p).symm
      (Set.powersetCard.lexFinChooseEquiv n p).symm := by
  ext r c; simp [Matrix.compound_apply]

/-- The order-`p` lexicographic compound of `1` is `1`. -/
@[simp] theorem lexCompound_one (p m : ℕ) : lexCompound p (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  rw [lexCompound_eq_compound_submatrix, compound_one, submatrix_one_equiv]

/-- **Binet–Cauchy functoriality for lexicographic compound matrices.** -/
theorem lexCompound_mul (p : ℕ) {l m n : ℕ} (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) :
    lexCompound p (A * B) = lexCompound p A * lexCompound p B := by
  rw [lexCompound_eq_compound_submatrix, compound_mul,
    ← submatrix_mul_equiv _ _ _ (Set.powersetCard.lexFinChooseEquiv m p).symm,
    ← lexCompound_eq_compound_submatrix, ← lexCompound_eq_compound_submatrix]

/-- Lexicographic compound matrices commute with transposition. -/
@[simp] theorem lexCompound_transpose (p : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    lexCompound p Aᵀ = (lexCompound p A)ᵀ := by
  ext r c
  rw [lexCompound_apply, transpose_apply, lexCompound_apply, ← transpose_submatrix, det_transpose]

/-- Scaling `A` by `c` scales `lexCompound p A` by `c ^ p`. -/
theorem lexCompound_smul (p : ℕ) {m n : ℕ} (c : R) (A : Matrix (Fin m) (Fin n) R) :
    lexCompound p (c • A) = (c ^ p) • lexCompound p A := by
  ext r s; rw [Matrix.smul_apply, lexCompound_apply, lexCompound_apply]
  change (c • A.submatrix _ _).det = c ^ p • (A.submatrix _ _).det
  rw [det_smul, Fintype.card_fin, smul_eq_mul]

/-- Ring homomorphisms commute entrywise with `Matrix.lexCompound`. -/
theorem map_lexCompound {S : Type*} [CommRing S] (φ : R →+* S) (p : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : (lexCompound p A).map φ = lexCompound p (A.map φ) := by
  ext r c
  rw [map_apply, lexCompound_apply, lexCompound_apply, RingHom.map_det, RingHom.mapMatrix_apply]
  rfl

/-- In degree `0`, `lexCompound 0 A = 1`. -/
@[simp] theorem lexCompound_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) R) : lexCompound 0 A = 1 := by
  rw [lexCompound_eq_compound_submatrix, compound_zero_right, submatrix_one_equiv]

/-- In the top degree `m`, `lexCompound m A = A.det • 1`. -/
theorem lexCompound_self {m : ℕ} (A : Matrix (Fin m) (Fin m) R) : lexCompound m A = A.det • 1 := by
  rw [lexCompound_eq_compound_submatrix, compound_self_fin, submatrix_smul, Pi.smul_apply,
    Pi.smul_apply, submatrix_one_equiv]

/-- **Sylvester–Franke theorem for lexicographic compound matrices.** -/
theorem det_lexCompound {p n : ℕ} (hp : 1 ≤ p) (A : Matrix (Fin n) (Fin n) R) :
    (lexCompound p A).det = A.det ^ (n - 1).choose (p - 1) := by
  rw [lexCompound_eq_compound_submatrix, det_submatrix_equiv_self, det_compound A hp,
    Fintype.card_fin]

/-- Unit characterization for `lexCompound p A` when `1 ≤ p ≤ n`. -/
theorem isUnit_lexCompound_iff {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) : IsUnit (lexCompound p A) ↔ IsUnit A := by
  have hpos : 0 < (n - 1).choose (p - 1) := Nat.choose_pos (by omega)
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_lexCompound hp, isUnit_pow_iff hpos.ne']

end LexCompound

end Matrix
