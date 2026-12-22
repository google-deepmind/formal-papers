module

public import PaperLib.KnotTheory.BraidWord.Homogeneous
public import PaperLib.KnotTheory.BraidWord.Planarity
public import PaperLib.KnotTheory.BraidWord.StrandPerm
public import TauCeti.KnotTheory.Markov.Conway

/-!
# Canonical Integral Seifert Matrices, S-Equivalence, and Homogeneous Markov Minimality

This module packages `w.seifertMatrix` into `w.integralSeifertMatrix : IntegralSquareMatrix` via
the lexicographic bijection `w.seifertLoopsFinEquiv`, proves `#w.seifertLoops + #w.usedLevels =
w.length`, establishes S-equivalence across Artin moves, cyclic rotations, Markov stabilizations,
used-level free cancellations, and Markov equivalence on all-level words, proves strand-order flip
laws, and derives Markov non-splittability and complexity minimality for homogeneous braids.

## Main declarations

- `TauCeti.BraidWord.seifertLoopsFinEquiv`, `TauCeti.BraidWord.integralSeifertMatrix`: canonical
  lexicographic `Fin`-indexing and integral square Seifert matrix with S-equivalence bridges.
- `TauCeti.BraidWord.card_seifertLoops_add_card_usedLevels`,
  `TauCeti.BraidWord.UsesAllLevels.card_seifertLoops_add`: homology rank identity and all-level law.
- `TauCeti.BraidWord.ArtinEquiv.sEquivalent_integralSeifertMatrix`,
  `TauCeti.BraidWord.sEquivalent_integralSeifertMatrix_rotate`,
  `TauCeti.BraidWord.sEquivalent_integralSeifertMatrix_stabilize`,
  `TauCeti.BraidWord.sEquivalent_integralSeifertMatrix_insert_of_mem_usedLevels`,
  `TauCeti.BraidWord.not_sEquivalent_nil_canceling_pair_two`: elementary S-equivalences and
  sharpness of the used-level hypothesis on `BraidWord 2`.
- `TauCeti.BraidWord.levelPad`, `TauCeti.BraidWord.exists_toBraid_eq_and_usesAllLevels`,
  `TauCeti.BraidWord.sEquivalent_integralSeifertMatrix_of_toBraid_eq`,
  `TauCeti.MarkovEquiv.sEquivalent_integralSeifertMatrix`: all-level padding and Markov
  S-equivalence.
- `TauCeti.BraidWord.selfLinking_flip`, `TauCeti.MarkovBraid.selfLinking_flip`,
  `TauCeti.BraidWord.IsPositive.selfLinking_of_usesAllLevels`: flip and all-level self-linking laws.
- `TauCeti.BraidWord.IsHomogeneous.usesAllLevels_of_markovEquiv`,
  `TauCeti.BraidWord.IsHomogeneous.not_markovEquiv_strandIncl`,
  `TauCeti.BraidWord.IsHomogeneous.card_seifertLoops_le_of_markovEquiv`,
  `TauCeti.BraidWord.IsHomogeneous.length_add_le_of_markovEquiv`: Stallings Markov non-splittability
  and homology-rank/word-length minimality.
-/

public section

open scoped Finset Matrix Polynomial
namespace TauCeti
/-! ### 1. Canonical Integral Square Matrix of a Closed Braid and S-Equivalence Bridges -/

namespace BraidWord
open BraidGroup KnotTheory Matrix
section CanonicalMatrix
private theorem sEquivalent_submatrix_perm {N : ℕ} (V : Matrix (Fin N) (Fin N) ℤ)
    (σ : Equiv.Perm (Fin N)) : IntegralSquareMatrix.SEquivalent ⟨N, V.submatrix σ σ⟩ ⟨N, V⟩ := by
  let P : Matrix (Fin N) (Fin N) ℤ := (1 : Matrix (Fin N) (Fin N) ℤ).submatrix σ id
  have hP : IsUnit P.det := by
    rw [Matrix.det_permute, Matrix.det_one, mul_one]; exact Units.isUnit _
  have hPt : Pᵀ = (1 : Matrix (Fin N) (Fin N) ℤ).submatrix id σ := by
    rw [Matrix.transpose_submatrix, Matrix.transpose_one]
  have hmul : P * V * Pᵀ = V.submatrix σ σ := by
    rw [hPt, Matrix.submatrix_one_mul_mul_submatrix_one]
  rw [← hmul]
  exact (IntegralSquareMatrix.sEquivalent_congr V P hP).symm

private theorem submatrix_mul_mul_transpose_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : Matrix ι ι ℤ) (P : Matrix ι ι ℤ) (e : κ ≃ ι) :
    (P * V * Pᵀ).submatrix e e = P.submatrix e e * V.submatrix e e * (P.submatrix e e)ᵀ := by
  ext a b; simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← e.sum_comp]

/-- Canonical lexicographic bijection `Fin #w.seifertLoops ≃ w.seifertLoops`, ordering Seifert
basis loops `(t, t') ∈ ℕ × ℕ` by `toLex` via `Finset.orderIsoOfFin`. -/
def seifertLoopsFinEquiv {n : ℕ} (w : BraidWord n) : Fin #w.seifertLoops ≃ w.seifertLoops :=
  ((w.seifertLoops.map toLex.toEmbedding).orderIsoOfFin (Finset.card_map _)).toEquiv.trans
    (toLex.subtypeEquiv fun _ ↦ by simp).symm

/-- Defining equation for `TauCeti.BraidWord.seifertLoopsFinEquiv`. -/
theorem seifertLoopsFinEquiv_def {n : ℕ} (w : BraidWord n) : w.seifertLoopsFinEquiv =
      ((w.seifertLoops.map toLex.toEmbedding).orderIsoOfFin (Finset.card_map _)).toEquiv.trans
        (toLex.subtypeEquiv fun _ ↦ by simp).symm := (rfl)

/-- Under `toLex`, `w.seifertLoopsFinEquiv` is strictly monotone on `Fin #w.seifertLoops`. -/
theorem strictMono_toLex_seifertLoopsFinEquiv {n : ℕ} (w : BraidWord n) :
    StrictMono (fun k : Fin #w.seifertLoops ↦ toLex (w.seifertLoopsFinEquiv k).val) :=
  fun _ _ hab ↦
    ((w.seifertLoops.map toLex.toEmbedding).orderIsoOfFin (Finset.card_map _)).strictMono hab

/-- Order-preserving strict comparison for `w.seifertLoopsFinEquiv` under `toLex`. -/
@[simp, grind =] theorem toLex_seifertLoopsFinEquiv_lt_iff {n : ℕ} (w : BraidWord n)
    {a b : Fin #w.seifertLoops} :
    toLex (w.seifertLoopsFinEquiv a).val < toLex (w.seifertLoopsFinEquiv b).val ↔ a < b :=
  (strictMono_toLex_seifertLoopsFinEquiv w).lt_iff_lt

/-- Order-preserving non-strict comparison for `w.seifertLoopsFinEquiv` under `toLex`. -/
@[simp, grind =] theorem toLex_seifertLoopsFinEquiv_le_iff {n : ℕ} (w : BraidWord n)
    {a b : Fin #w.seifertLoops} :
    toLex (w.seifertLoopsFinEquiv a).val ≤ toLex (w.seifertLoopsFinEquiv b).val ↔ a ≤ b :=
  (strictMono_toLex_seifertLoopsFinEquiv w).le_iff_le

/-- The canonical integral square Seifert matrix `⟨#w.seifertLoops, Ṽ(w)⟩` of `w : BraidWord n`,
obtained by reindexing `w.seifertMatrix` along `w.seifertLoopsFinEquiv`. -/
@[expose] def integralSeifertMatrix {n : ℕ} (w : BraidWord n) : IntegralSquareMatrix :=
  ⟨#w.seifertLoops, w.seifertMatrix.submatrix w.seifertLoopsFinEquiv w.seifertLoopsFinEquiv⟩

/-- Defining equation for `TauCeti.BraidWord.integralSeifertMatrix`. -/
theorem integralSeifertMatrix_def {n : ℕ} (w : BraidWord n) : w.integralSeifertMatrix =
      ⟨#w.seifertLoops,
        w.seifertMatrix.submatrix w.seifertLoopsFinEquiv w.seifertLoopsFinEquiv⟩ := (rfl)

/-- The size of `w.integralSeifertMatrix` is `#w.seifertLoops`. -/
@[simp, grind =] theorem fst_integralSeifertMatrix {n : ℕ} (w : BraidWord n) :
    w.integralSeifertMatrix.1 = #w.seifertLoops := (rfl)

/-- Entry `(a, b)` of `w.integralSeifertMatrix` evaluates `w.seifertMatrix` at the
`w.seifertLoopsFinEquiv`-indexed Seifert loops. -/
@[simp, grind =] theorem snd_integralSeifertMatrix_apply {n : ℕ} (w : BraidWord n)
    (a b : Fin #w.seifertLoops) : w.integralSeifertMatrix.2 a b =
      w.seifertMatrix (w.seifertLoopsFinEquiv a) (w.seifertLoopsFinEquiv b) := (rfl)

/-- Any bijective `Fin N`-indexing of `w.seifertLoops` produces an integral square matrix
S-equivalent to `w.integralSeifertMatrix` via permutation-matrix congruence. -/
theorem sEquivalent_submatrix_integralSeifertMatrix {n N : ℕ} (w : BraidWord n)
    (e : Fin N ≃ w.seifertLoops) : IntegralSquareMatrix.SEquivalent
      ⟨N, w.seifertMatrix.submatrix e e⟩ w.integralSeifertMatrix := by
  have hN : N = #w.seifertLoops := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e
  subst hN
  let σ : Equiv.Perm (Fin #w.seifertLoops) := e.trans w.seifertLoopsFinEquiv.symm
  have hsub : w.seifertMatrix.submatrix e e =
      (w.seifertMatrix.submatrix w.seifertLoopsFinEquiv w.seifertLoopsFinEquiv).submatrix σ σ := by
    ext a b; simp [σ]
  rw [integralSeifertMatrix_def, hsub]
  exact sEquivalent_submatrix_perm _ σ

/-- If `w'.seifertMatrix` is obtained from `w.seifertMatrix` by unimodular congruence `P` and loop
relabeling `ι`, then `w'.integralSeifertMatrix` and `w.integralSeifertMatrix` are S-equivalent. -/
theorem sEquivalent_integralSeifertMatrix_of_congr {n m : ℕ} {w : BraidWord n} {w' : BraidWord m}
    (ι : w'.seifertLoops ≃ w.seifertLoops) (P : Matrix w.seifertLoops w.seifertLoops ℤ)
    (hP : IsUnit P.det) (hW : w'.seifertMatrix = (P * w.seifertMatrix * Pᵀ).submatrix ι ι) :
    IntegralSquareMatrix.SEquivalent w'.integralSeifertMatrix w.integralSeifertMatrix := by
  let V₀ := w.seifertMatrix.submatrix w.seifertLoopsFinEquiv w.seifertLoopsFinEquiv
  have hcard : #w'.seifertLoops = #w.seifertLoops := by
    simpa only [Fintype.card_coe] using Fintype.card_congr ι
  let e' : Fin #w.seifertLoops ≃ w'.seifertLoops :=
    (finCongr hcard.symm).trans w'.seifertLoopsFinEquiv
  let Q := P.submatrix w.seifertLoopsFinEquiv w.seifertLoopsFinEquiv
  have hQ : IsUnit Q.det := by simpa only [Q, Matrix.det_submatrix_equiv_self] using hP
  let σ : Equiv.Perm (Fin #w.seifertLoops) := e'.trans (ι.trans w.seifertLoopsFinEquiv.symm)
  have hsub : w'.seifertMatrix.submatrix e' e' = (Q * V₀ * Qᵀ).submatrix σ σ := by
    have hmul := submatrix_mul_mul_transpose_equiv w.seifertMatrix P w.seifertLoopsFinEquiv
    dsimp only [Q, V₀]; rw [← hmul]; ext a b; simp [hW, σ]
  refine (sEquivalent_submatrix_integralSeifertMatrix w' e').symm.trans ?_
  rw [integralSeifertMatrix_def, hsub]
  exact (sEquivalent_submatrix_perm _ σ).trans
    (IntegralSquareMatrix.sEquivalent_congr V₀ Q hQ).symm

private theorem sEquivalent_integralSeifertMatrix_of_congr_submatrix {n m : ℕ}
    {w : BraidWord n} {w' : BraidWord m} (ι : w.seifertLoops ⊕ Fin 2 ≃ w'.seifertLoops)
    (P : Matrix (w.seifertLoops ⊕ Fin 2) (w.seifertLoops ⊕ Fin 2) ℤ)
    (M : Matrix (w.seifertLoops ⊕ Fin 2) (w.seifertLoops ⊕ Fin 2) ℤ)
    (MFin : Matrix (Fin (#w.seifertLoops + 2)) (Fin (#w.seifertLoops + 2)) ℤ)
    (hP : IsUnit P.det) (hPV : P * w'.seifertMatrix.submatrix ι ι * Pᵀ = M)
    (hM : M.submatrix
      (finSumFinEquiv.symm.trans (Equiv.sumCongr w.seifertLoopsFinEquiv (Equiv.refl (Fin 2))))
      (finSumFinEquiv.symm.trans (Equiv.sumCongr w.seifertLoopsFinEquiv (Equiv.refl (Fin 2)))) =
      MFin)
    (hmove : IntegralSquareMatrix.SEquivalent w.integralSeifertMatrix ⟨#w.seifertLoops + 2, MFin⟩) :
    IntegralSquareMatrix.SEquivalent w'.integralSeifertMatrix w.integralSeifertMatrix := by
  let f : Fin (#w.seifertLoops + 2) ≃ w.seifertLoops ⊕ Fin 2 :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr w.seifertLoopsFinEquiv (Equiv.refl (Fin 2)))
  let Q := P.submatrix f f
  have hQ : IsUnit Q.det := by simpa only [Q, Matrix.det_submatrix_equiv_self] using hP
  have hcongr : Q * w'.seifertMatrix.submatrix (f.trans ι) (f.trans ι) * Qᵀ = MFin := by
    have hcomp : (w'.seifertMatrix.submatrix ι ι).submatrix f f =
        w'.seifertMatrix.submatrix (f.trans ι) (f.trans ι) := by ext a b; rfl
    rw [← hcomp, ← submatrix_mul_mul_transpose_equiv _ P f, hPV, hM]
  refine (sEquivalent_submatrix_integralSeifertMatrix w' (f.trans ι)).symm.trans ?_
  have hstep1 := IntegralSquareMatrix.sEquivalent_congr
    (w'.seifertMatrix.submatrix (f.trans ι) (f.trans ι)) Q hQ
  rw [hcongr] at hstep1
  exact hstep1.trans hmove.symm

/-- If `w'.seifertMatrix` reindexed along `ι : w.seifertLoops ⊕ Fin 2 ≃ w'.seifertLoops` is
unimodularly congruent via `P` to `enlargeRow w.seifertMatrix η`, then `w'.integralSeifertMatrix`
and `w.integralSeifertMatrix` are S-equivalent. -/
theorem sEquivalent_integralSeifertMatrix_of_enlargeRow {n m : ℕ}
    {w : BraidWord n} {w' : BraidWord m} (ι : w.seifertLoops ⊕ Fin 2 ≃ w'.seifertLoops)
    (P : Matrix (w.seifertLoops ⊕ Fin 2) (w.seifertLoops ⊕ Fin 2) ℤ) (η : w.seifertLoops → ℤ)
    (hP : IsUnit P.det)
    (hPV : P * w'.seifertMatrix.submatrix ι ι * Pᵀ = enlargeRow w.seifertMatrix η) :
    IntegralSquareMatrix.SEquivalent w'.integralSeifertMatrix w.integralSeifertMatrix :=
  sEquivalent_integralSeifertMatrix_of_congr_submatrix ι P _
    (enlargeRowFin (w.seifertMatrix.submatrix w.seifertLoopsFinEquiv w.seifertLoopsFinEquiv)
      (η ∘ w.seifertLoopsFinEquiv)) hP hPV
    (by
      rw [enlargeRowFin_def]; ext a b; simp only [Matrix.submatrix_apply, Equiv.trans_apply]
      rcases finSumFinEquiv.symm a with a' | a' <;> rcases finSumFinEquiv.symm b with b' | b' <;>
        (try fin_cases a') <;> (try fin_cases b') <;> simp)
    (by
      rw [integralSeifertMatrix_def]
      exact IntegralSquareMatrix.sEquivalent_enlargeRow _ _)

/-- If `w'.seifertMatrix` reindexed along `ι : w.seifertLoops ⊕ Fin 2 ≃ w'.seifertLoops` is
unimodularly congruent via `P` to `enlargeColumn w.seifertMatrix ξ`, then `w'.integralSeifertMatrix`
and `w.integralSeifertMatrix` are S-equivalent. -/
theorem sEquivalent_integralSeifertMatrix_of_enlargeColumn {n m : ℕ}
    {w : BraidWord n} {w' : BraidWord m} (ι : w.seifertLoops ⊕ Fin 2 ≃ w'.seifertLoops)
    (P : Matrix (w.seifertLoops ⊕ Fin 2) (w.seifertLoops ⊕ Fin 2) ℤ) (ξ : w.seifertLoops → ℤ)
    (hP : IsUnit P.det)
    (hPV : P * w'.seifertMatrix.submatrix ι ι * Pᵀ = enlargeColumn w.seifertMatrix ξ) :
    IntegralSquareMatrix.SEquivalent w'.integralSeifertMatrix w.integralSeifertMatrix :=
  sEquivalent_integralSeifertMatrix_of_congr_submatrix ι P _
    (enlargeColumnFin (w.seifertMatrix.submatrix w.seifertLoopsFinEquiv w.seifertLoopsFinEquiv)
      (ξ ∘ w.seifertLoopsFinEquiv)) hP hPV
    (by
      rw [enlargeColumnFin_def]; ext a b; simp only [Matrix.submatrix_apply, Equiv.trans_apply]
      rcases finSumFinEquiv.symm a with a' | a' <;> rcases finSumFinEquiv.symm b with b' | b' <;>
        (try fin_cases a') <;> (try fin_cases b') <;> simp)
    (by
      rw [integralSeifertMatrix_def]
      exact IntegralSquareMatrix.sEquivalent_enlargeColumn _ _)
end CanonicalMatrix

/-! ### 2. Homology Rank Identity and Elementary Word/Stabilization S-Equivalence -/

section RankAndElementary
/-- **Homology rank identity**: for every braid word `w : BraidWord n`, the number of canonical
Seifert basis loops plus the number of used generator levels equals `w.length`. -/
theorem card_seifertLoops_add_card_usedLevels {n : ℕ} (w : BraidWord n) :
    #w.seifertLoops + #w.usedLevels = w.length := by
  let loopEmb : w.seifertLoops ↪ Fin w.length :=
    ⟨fun a ↦ ⟨a.val.1, ((w.mem_seifertLoops).mp a.property).fst_lt_length⟩,
     fun a b h ↦ Subtype.ext <|
       ((w.mem_seifertLoops).mp a.property).eq_of_fst_eq ((w.mem_seifertLoops).mp b.property)
           (Fin.ext_iff.mp h)⟩
  let lastPos (i : Fin (n - 1)) : ℕ :=
    Nat.findGreatest (fun j ↦ w.levelAt j = some (i : ℕ)) w.length
  have hlast_spec {i : Fin (n - 1)} (hi : i ∈ w.usedLevels) :
      lastPos i < w.length ∧ w.levelAt (lastPos i) = some (i : ℕ) ∧
        ∀ k, lastPos i < k → w.levelAt k ≠ some (i : ℕ) := by
    obtain ⟨x, hx, rfl⟩ := mem_usedLevels.mp hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have htl : w.levelAt (lastPos w[k].1) = some (w[k].1 : ℕ) :=
      Nat.findGreatest_spec (P := fun j ↦ w.levelAt j = some (w[k].1 : ℕ))
        hk.le (w.levelAt_of_lt hk)
    refine ⟨(w.levelAt_ne_none_iff).mp (by simp [htl]), htl, fun j hj hjl ↦ ?_⟩
    exact Nat.findGreatest_is_greatest hj ((w.levelAt_ne_none_iff).mp (by simp [hjl])).le hjl
  let S₁ : Finset (Fin w.length) := Finset.univ.map loopEmb
  let S₂ : Finset (Fin w.length) :=
    w.usedLevels.attach.image fun i ↦ ⟨lastPos i.val, (hlast_spec i.property).1⟩
  have hcard1 : #S₁ = #w.seifertLoops := by rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
  have hcard2 : #S₂ = #w.usedLevels := by
    rw [Finset.card_image_of_injective, Finset.card_attach]; intro a b hab
    have hab' : lastPos a.val = lastPos b.val := Fin.ext_iff.mp hab
    have ha := (hlast_spec a.property).2.1; have hb := (hlast_spec b.property).2.1; rw [hab'] at ha
    exact Subtype.ext (Fin.ext (Option.some_inj.mp (ha.symm.trans hb)))
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp ht1; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ht2
    have ha := (w.mem_seifertLoops).mp a.property; have hspec := hlast_spec i.property
    have heq : a.val.1 = lastPos i.val := (Fin.ext_iff.mp hi).symm
    have hl : w.levelAt a.val.2 = some (i.val : ℕ) := by
      rw [(w.isSeifertLoop_iff.mp ha).2.2.1, heq, hspec.2.1]
    exact hspec.2.2 a.val.2 (heq ▸ ha.fst_lt_snd) hl
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext t; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    let i : Fin (n - 1) := w[t.val].1
    have hi : i ∈ w.usedLevels := mem_usedLevels.mpr ⟨w[t.val], List.getElem_mem t.isLt, rfl⟩
    have hspec := hlast_spec hi
    have htle : t.val ≤ lastPos i := by_contra fun hlt ↦
      hspec.2.2 t.val (not_le.mp hlt) (w.levelAt_of_lt t.isLt)
    rcases eq_or_lt_of_le htle with heq | hlt
    · exact Or.inr (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, Fin.ext heq.symm⟩)
    · refine Or.inl ?_
      have hex : ∃ k, t.val < k ∧ w.levelAt k = some (i : ℕ) := ⟨lastPos i, hlt, hspec.2.1⟩
      classical
      have hq : t.val < Nat.find hex ∧ w.levelAt (Nat.find hex) = some (i : ℕ) := Nat.find_spec hex
      have hloop : w.IsSeifertLoop (t.val, Nat.find hex) := (w.isSeifertLoop_iff).mpr
        ⟨hq.1, (w.levelAt_ne_none_iff).mp (by simp [hq.2]),
          hq.2.trans (w.levelAt_of_lt t.isLt).symm,
          fun k hk1 hk2 hkl ↦ Nat.find_min hex hk1 ⟨hk2, hkl.trans (w.levelAt_of_lt t.isLt)⟩⟩
      exact Finset.mem_map.mpr
        ⟨⟨(t.val, Nat.find hex), (w.mem_seifertLoops).mpr hloop⟩, Finset.mem_univ _, rfl⟩
  calc #w.seifertLoops + #w.usedLevels
      = #S₁ + #S₂ := by rw [hcard1, hcard2]
    _ = #(S₁ ∪ S₂) := (Finset.card_union_of_disjoint hdisj).symm
    _ = #(Finset.univ : Finset (Fin w.length)) := by rw [hunion]
    _ = w.length := by simp

/-- For `w : BraidWord (n + 1)` using all `n` levels, `#w.seifertLoops + n = w.length`. -/
theorem UsesAllLevels.card_seifertLoops_add {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.UsesAllLevels) : #w.seifertLoops + n = w.length := by
  have h := card_seifertLoops_add_card_usedLevels w
  have hu_eq : w.usedLevels = Finset.univ := (usesAllLevels_def w) ▸ hw
  have hu : #w.usedLevels = n := by
    rw [hu_eq, Finset.card_univ, Fintype.card_fin]
    omega
  omega

/-- Any braid word `w : BraidWord (n + 1)` using all `n` levels has length at least `n`. -/
theorem UsesAllLevels.le_length {n : ℕ} {w : BraidWord (n + 1)} (hw : w.UsesAllLevels) :
    n ≤ w.length := by have h := hw.card_seifertLoops_add; omega

/-- For `w : BraidWord (n + 1)` using all `n` levels, `#w.seifertLoops = w.length - n`. -/
theorem UsesAllLevels.card_seifertLoops {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.UsesAllLevels) : #w.seifertLoops = w.length - n := by
  have h := hw.card_seifertLoops_add; omega

/-- One Artin step between braid words produces S-equivalent canonical integral Seifert matrices. -/
theorem ArtinStep.sEquivalent_integralSeifertMatrix {n : ℕ} {w w' : BraidWord n}
    (h : ArtinStep w w') :
    IntegralSquareMatrix.SEquivalent w.integralSeifertMatrix w'.integralSeifertMatrix := by
  obtain ⟨ι, P, hP, hW⟩ := exists_seifertMatrix_of_artinStep h
  exact (sEquivalent_integralSeifertMatrix_of_congr ι P hP hW).symm

/-- Artin-equivalent braid words have S-equivalent canonical integral Seifert matrices. -/
theorem ArtinEquiv.sEquivalent_integralSeifertMatrix {n : ℕ} {w w' : BraidWord n}
    (h : ArtinEquiv w w') :
    IntegralSquareMatrix.SEquivalent w.integralSeifertMatrix w'.integralSeifertMatrix :=
  h.induction (fun hs ↦ hs.sEquivalent_integralSeifertMatrix)
    (fun v ↦ IntegralSquareMatrix.SEquivalent.refl v.integralSeifertMatrix)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- Moving the first letter `x` of `x :: v` to the end produces an S-equivalent canonical integral
Seifert matrix. -/
theorem sEquivalent_integralSeifertMatrix_append_singleton {n : ℕ}
    (x : Fin (n - 1) × ℤˣ) (v : BraidWord n) : IntegralSquareMatrix.SEquivalent
      (v ++ [x]).integralSeifertMatrix (integralSeifertMatrix (n := n) (x :: v)) := by
  obtain ⟨ι, P, hP, hW⟩ := exists_seifertMatrix_append_singleton x v
  exact sEquivalent_integralSeifertMatrix_of_congr ι P hP hW

/-- Every `k`-step cyclic rotation `w.rotate k` has canonical integral Seifert matrix S-equivalent
to that of `w`. -/
theorem sEquivalent_integralSeifertMatrix_rotate {n : ℕ} (w : BraidWord n) (k : ℕ) :
    IntegralSquareMatrix.SEquivalent
      (integralSeifertMatrix (n := n) (w.rotate k)) w.integralSeifertMatrix := by
  induction k with
  | zero => rw [List.rotate_zero]
  | succ k ih =>
    rw [← List.rotate_rotate]
    rcases h : w.rotate k with _ | ⟨x, v⟩
    · rw [h] at ih; simpa only [List.rotate_nil] using ih
    · rw [h] at ih; rw [List.rotate_cons_succ, List.rotate_zero]
      exact (sEquivalent_integralSeifertMatrix_append_singleton x v).trans ih

/-- Markov stabilization `w.stabilize ε` on `n + 1` strands produces an S-equivalent canonical
integral Seifert matrix. -/
theorem sEquivalent_integralSeifertMatrix_stabilize {n : ℕ} (w : BraidWord (n + 1)) (ε : ℤˣ) :
    IntegralSquareMatrix.SEquivalent
      (w.stabilize ε).integralSeifertMatrix w.integralSeifertMatrix := by
  obtain ⟨ι, hW⟩ := exists_seifertMatrix_stabilize w ε
  exact sEquivalent_integralSeifertMatrix_of_congr ι 1 (by simp) (by simpa using hW)

/-- Inserting a canceling pair `(i, ε), (i, -ε)` on an already-used level `i ∈ (u ++ v).usedLevels`
produces an S-equivalent canonical integral Seifert matrix. -/
theorem sEquivalent_integralSeifertMatrix_insert_of_mem_usedLevels {n : ℕ}
    (u v : BraidWord n) {i : Fin (n - 1)} (ε : ℤˣ) (hi : i ∈ (u ++ v).usedLevels) :
    IntegralSquareMatrix.SEquivalent
      (u ++ (i, ε) :: (i, -ε) :: v).integralSeifertMatrix
      (u ++ v).integralSeifertMatrix := by
  have hex : ∃ x ∈ u ++ v, x.1 = i := mem_usedLevels.mp hi
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨ι, P, η, hP, hPV⟩ := exists_seifertMatrix_insert_congr_enlargeRow u v i hex
    exact sEquivalent_integralSeifertMatrix_of_enlargeRow ι P η hP hPV
  · obtain ⟨ι, P, ξ, hP, hPV⟩ := exists_seifertMatrix_insert_congr_enlargeColumn u v i hex
    simpa only [neg_neg] using sEquivalent_integralSeifertMatrix_of_enlargeColumn ι P ξ hP hPV

/-- A free-cancellation step that preserves `usedLevels` produces S-equivalent canonical integral
Seifert matrices. -/
theorem FreeCancelStep.sEquivalent_integralSeifertMatrix_of_usedLevels_eq {n : ℕ}
    {w w' : BraidWord n} (h : FreeCancelStep w w') (hl : w.usedLevels = w'.usedLevels) :
    IntegralSquareMatrix.SEquivalent w.integralSeifertMatrix w'.integralSeifertMatrix := by
  cases h with
  | insert u v i ε =>
    have hi : i ∈ (u ++ v).usedLevels := by
      rw [hl]; exact mem_usedLevels.mpr ⟨(i, ε), by simp, rfl⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (sEquivalent_integralSeifertMatrix_insert_of_mem_usedLevels u v ε hi).symm
  | delete u v i ε =>
    have hi : i ∈ (u ++ v).usedLevels := by
      rw [← hl]; exact mem_usedLevels.mpr ⟨(i, ε), by simp, rfl⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      sEquivalent_integralSeifertMatrix_insert_of_mem_usedLevels u v ε hi

/-- On `2` strands, `[]` and `[(0, 1), (0, -1)]` represent the same trivial braid `1 ∈ B₂`. -/
theorem toBraid_nil_eq_canceling_pair_two :
    toBraid ([] : BraidWord 2) = toBraid ([(0, 1), (0, -1)] : BraidWord 2) := by
  rw [toBraid_nil, toBraid_cons, toBraid_cons, toBraid_nil, mul_one]; simp

/-- The empty braid word has no Seifert basis loops. -/
@[simp] theorem seifertLoops_nil (n : ℕ) : seifertLoops ([] : BraidWord n) = ∅ := by
  ext p; simp [isSeifertLoop_iff]

/-- The empty braid word on `n` strands has canonical integral Seifert matrix of size `0`. -/
theorem fst_integralSeifertMatrix_nil (n : ℕ) :
    (integralSeifertMatrix ([] : BraidWord n)).1 = 0 := by
  rw [fst_integralSeifertMatrix, seifertLoops_nil, Finset.card_empty]

/-- On `2` strands, the canceling pair `[(0, 1), (0, -1)]` has canonical integral Seifert matrix
of size `1`. -/
theorem fst_integralSeifertMatrix_canceling_pair_two :
    (integralSeifertMatrix ([(0, 1), (0, -1)] : BraidWord 2)).1 = 1 := by
  let w : BraidWord 2 := [(0, 1), (0, -1)]
  have hall : w.UsesAllLevels := by
    rw [usesAllLevels_iff]
    intro i; fin_cases i; exact ⟨(0, 1), by simp [w], rfl⟩
  exact hall.card_seifertLoops

/-- **Sharpness of the used-level hypothesis**: on `2` strands, `[]` and `[(0, 1), (0, -1)]`
represent the same braid `1 ∈ B₂`, yet their canonical integral Seifert matrices have sizes `0`
and `1` and are therefore not S-equivalent. -/
theorem not_sEquivalent_nil_canceling_pair_two : ¬ IntegralSquareMatrix.SEquivalent
        (integralSeifertMatrix ([] : BraidWord 2))
        (integralSeifertMatrix ([(0, 1), (0, -1)] : BraidWord 2)) := by
  intro h
  have hmod := h.size_mod_two_eq
  rw [fst_integralSeifertMatrix_nil, fst_integralSeifertMatrix_canceling_pair_two] at hmod
  omega
end RankAndElementary

/-! ### 3. All-Level Padding, Braid-Level S-Equivalence, and Markov S-Equivalence -/

section AllLevelAndMarkov
/-- Canonical trivial-braid padding word on `n` strands, concatenating `[(i, 1), (i, -1)]` over all
generator levels `i : Fin (n - 1)`. -/
def levelPad (n : ℕ) : BraidWord n :=
  (List.finRange (n - 1)).flatMap fun i ↦ [(i, 1), (i, -1)]

/-- Defining equation for `TauCeti.BraidWord.levelPad`. -/
theorem levelPad_def (n : ℕ) :
    levelPad n = (List.finRange (n - 1)).flatMap fun i ↦ [(i, 1), (i, -1)] := (rfl)

/-- The padding word `levelPad n` represents the identity braid `1 ∈ BraidGroup n`. -/
@[simp] theorem toBraid_levelPad (n : ℕ) : (levelPad n).toBraid = 1 := by
  have haux : ∀ l : List (Fin (n - 1)),
      toBraid (l.flatMap fun i ↦ ([(i, 1), (i, -1)] : BraidWord n)) = 1 := by
    intro l; induction l with
    | nil => rw [List.flatMap_nil, toBraid_nil]
    | cons i l ih =>
      rw [List.flatMap_cons, toBraid_append, ih, mul_one, toBraid_cons, toBraid_cons, toBraid_nil,
        mul_one]; simp
  exact haux (List.finRange (n - 1))

private theorem mem_usedLevels_levelPad {n : ℕ} (i : Fin (n - 1)) :
    i ∈ (levelPad n).usedLevels := by
  rw [mem_usedLevels_iff_exists_sign]
  exact ⟨1, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩⟩

/-- The padding word `levelPad n` uses every generator level in `Fin (n - 1)`. -/
@[simp, grind =] theorem usedLevels_levelPad (n : ℕ) : (levelPad n).usedLevels = Finset.univ :=
  Finset.eq_univ_of_forall mem_usedLevels_levelPad

/-- Appending `levelPad n` to any braid word `z : BraidWord n` produces an all-level word. -/
@[simp] theorem usesAllLevels_append_levelPad {n : ℕ} (z : BraidWord n) :
    (z ++ levelPad n).UsesAllLevels := by
  rw [usesAllLevels_def, usedLevels_append, usedLevels_levelPad]; simp

/-- If `z : BraidWord n` already uses all levels, appending `levelPad n` preserves S-equivalence
of `integralSeifertMatrix`. -/
theorem UsesAllLevels.sEquivalent_integralSeifertMatrix_append_levelPad {n : ℕ}
    {z : BraidWord n} (hz : z.UsesAllLevels) : IntegralSquareMatrix.SEquivalent
      (z ++ levelPad n).integralSeifertMatrix z.integralSeifertMatrix := by
  have haux : ∀ (l : List (Fin (n - 1))) (u : BraidWord n), u.UsesAllLevels →
      IntegralSquareMatrix.SEquivalent
        (u ++ l.flatMap fun i ↦ ([(i, 1), (i, -1)] : BraidWord n)).integralSeifertMatrix
        u.integralSeifertMatrix := by
    intro l; induction l with
    | nil =>
      intro u _; simp only [List.flatMap_nil, List.append_nil]
      exact IntegralSquareMatrix.SEquivalent.refl _
    | cons i l ih =>
      intro u hu
      have hu_eq : u.usedLevels = Finset.univ := (usesAllLevels_def u) ▸ hu
      have hu' : (u ++ [(i, 1), (i, -1)]).UsesAllLevels := by
        rw [usesAllLevels_def, usedLevels_append, hu_eq]; simp
      have hstep : IntegralSquareMatrix.SEquivalent
          (u ++ [(i, 1), (i, -1)]).integralSeifertMatrix u.integralSeifertMatrix := by
        simpa only [List.append_nil] using
          sEquivalent_integralSeifertMatrix_insert_of_mem_usedLevels u [] 1
            (by simpa using usesAllLevels_iff_forall_mem_usedLevels.mp hu i)
      simpa only [List.flatMap_cons, List.append_assoc] using (ih _ hu').trans hstep
  exact haux (List.finRange (n - 1)) z hz

/-- Appending `levelPad n` turns every `WordEquiv` chain into an S-equivalence of canonical
integral Seifert matrices. -/
theorem WordEquiv.sEquivalent_integralSeifertMatrix_append_levelPad {n : ℕ}
    {w w' : BraidWord n} (h : WordEquiv w w') : IntegralSquareMatrix.SEquivalent
      (w ++ levelPad n).integralSeifertMatrix (w' ++ levelPad n).integralSeifertMatrix := by
  have hartin {u v : BraidWord n} (hs : ArtinStep u v) : IntegralSquareMatrix.SEquivalent
        (u ++ levelPad n).integralSeifertMatrix (v ++ levelPad n).integralSeifertMatrix :=
    ((ArtinEquiv.of_step hs).append_right (levelPad n)).sEquivalent_integralSeifertMatrix
  have hcancel {u v : BraidWord n} (hs : FreeCancelStep u v) : IntegralSquareMatrix.SEquivalent
        (u ++ levelPad n).integralSeifertMatrix (v ++ levelPad n).integralSeifertMatrix := by
    refine (hs.append_right (levelPad n)).sEquivalent_integralSeifertMatrix_of_usedLevels_eq ?_
    have hu : (u ++ levelPad n).usedLevels = Finset.univ :=
      (usesAllLevels_def _) ▸ usesAllLevels_append_levelPad u
    have hv : (v ++ levelPad n).usedLevels = Finset.univ :=
      (usesAllLevels_def _) ▸ usesAllLevels_append_levelPad v
    rw [hu, hv]
  exact h.induction hartin hcancel
    (fun u ↦ IntegralSquareMatrix.SEquivalent.refl (u ++ levelPad n).integralSeifertMatrix)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- Every braid `b : BraidGroup n` is represented by at least one braid word using all generator
levels. -/
theorem exists_toBraid_eq_and_usesAllLevels {n : ℕ} (b : BraidGroup n) :
    ∃ w : BraidWord n, w.toBraid = b ∧ w.UsesAllLevels := by
  obtain ⟨u, rfl⟩ := toBraid_surjective b
  exact ⟨u ++ levelPad n, by rw [toBraid_append, toBraid_levelPad, mul_one],
    usesAllLevels_append_levelPad u⟩

/-- **All-level braid-word S-equivalence**: if `w` and `w'` on `n` strands represent the same braid
and both use all levels, then `w.integralSeifertMatrix` and `w'.integralSeifertMatrix` are
S-equivalent. -/
theorem sEquivalent_integralSeifertMatrix_of_toBraid_eq {n : ℕ} {w w' : BraidWord n}
    (hb : w.toBraid = w'.toBraid) (hw : w.UsesAllLevels) (hw' : w'.UsesAllLevels) :
    IntegralSquareMatrix.SEquivalent w.integralSeifertMatrix w'.integralSeifertMatrix :=
  hw.sEquivalent_integralSeifertMatrix_append_levelPad.symm.trans
    (((toBraid_eq_iff_wordEquiv.mp hb).sEquivalent_integralSeifertMatrix_append_levelPad).trans
      hw'.sEquivalent_integralSeifertMatrix_append_levelPad)
end AllLevelAndMarkov
end BraidWord

section MarkovSEquivalence
open BraidGroup BraidWord KnotTheory
private theorem sEquivalent_of_isMarkovMove_aux {β γ : MarkovBraid} (h : IsMarkovMove β γ) :
    ∀ (w : BraidWord (β.predStrands + 1)) (w' : BraidWord (γ.predStrands + 1)),
      w.toBraid = β.braid → w'.toBraid = γ.braid →
      w.UsesAllLevels → w'.UsesAllLevels →
      IntegralSquareMatrix.SEquivalent w.integralSeifertMatrix w'.integralSeifertMatrix := by
  cases h with
  | @conj k b c =>
    intro w w' hb hc hw hw'
    dsimp only at w w' hb hc
    obtain ⟨u, rfl⟩ := toBraid_surjective c
    let uInv : BraidWord (k + 1) := u.reverse.map fun x ↦ (x.1, -x.2)
    have huInv : uInv.toBraid = u.toBraid⁻¹ := toBraid_reverse_map_neg u
    have hw'_eq : w'.usedLevels = Finset.univ := (usesAllLevels_def w') ▸ hw'
    have hall1 : (u ++ (w' ++ uInv)).UsesAllLevels := by
      rw [usesAllLevels_def, usedLevels_append, usedLevels_append, hw'_eq]; simp
    have hall2 : (w' ++ uInv ++ u).UsesAllLevels := by
      rw [usesAllLevels_def, usedLevels_append, usedLevels_append, hw'_eq]; simp
    have hconj : w.toBraid = (u ++ (w' ++ uInv)).toBraid := by
      rw [hb, ← hc, toBraid_append, toBraid_append, huInv, mul_assoc]
    have hrot : IntegralSquareMatrix.SEquivalent
        (w' ++ uInv ++ u).integralSeifertMatrix (u ++ (w' ++ uInv)).integralSeifertMatrix := by
      have hr := sEquivalent_integralSeifertMatrix_rotate (u ++ (w' ++ uInv)) u.length
      rw [List.rotate_append_length_eq, ← List.append_assoc] at hr
      simpa only [List.append_assoc] using hr
    have hcancel : (w' ++ uInv ++ u).toBraid = w'.toBraid := by
      rw [toBraid_append, toBraid_append, huInv, mul_assoc, inv_mul_cancel, mul_one]
    exact (sEquivalent_integralSeifertMatrix_of_toBraid_eq hconj hw hall1).trans
      (hrot.symm.trans (sEquivalent_integralSeifertMatrix_of_toBraid_eq hcancel hall2 hw'))
  | @stabilize k b =>
    intro w w' hb hc hw hw'
    dsimp only at w w' hb hc
    have hstab_all : (w'.stabilize 1).UsesAllLevels := (usesAllLevels_stabilize w' 1).mpr hw'
    have hstab_braid : w.toBraid = (w'.stabilize 1).toBraid := by
      rw [hb, ← hc, toBraid_stabilize, Units.val_one, zpow_one]
    exact (sEquivalent_integralSeifertMatrix_of_toBraid_eq hstab_braid hw hstab_all).trans
      (sEquivalent_integralSeifertMatrix_stabilize w' 1)
  | @stabilizeInv k b =>
    intro w w' hb hc hw hw'
    dsimp only at w w' hb hc
    have hstab_all : (w'.stabilize (-1)).UsesAllLevels :=
      (usesAllLevels_stabilize w' (-1)).mpr hw'
    have hstab_braid : w.toBraid = (w'.stabilize (-1)).toBraid := by
      rw [hb, ← hc, toBraid_stabilize, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    exact (sEquivalent_integralSeifertMatrix_of_toBraid_eq hstab_braid hw hstab_all).trans
      (sEquivalent_integralSeifertMatrix_stabilize w' (-1))

/-- If a single Markov move relates `⟨n, w.toBraid⟩` and `⟨m, w'.toBraid⟩` for all-level braid words
`w` and `w'`, then `w.integralSeifertMatrix` and `w'.integralSeifertMatrix` are S-equivalent. -/
theorem IsMarkovMove.sEquivalent_integralSeifertMatrix {n m : ℕ}
    {w : BraidWord (n + 1)} {w' : BraidWord (m + 1)}
    (h : IsMarkovMove ⟨n, w.toBraid⟩ ⟨m, w'.toBraid⟩)
    (hw : w.UsesAllLevels) (hw' : w'.UsesAllLevels) :
    IntegralSquareMatrix.SEquivalent w.integralSeifertMatrix w'.integralSeifertMatrix :=
  sEquivalent_of_isMarkovMove_aux h w w' rfl rfl hw hw'

/-- **Markov S-equivalence of canonical closed-braid Seifert matrices**: if `w : BraidWord (n + 1)`
uses all `n` levels, `w' : BraidWord (m + 1)` uses all `m` levels, and `⟨n, w.toBraid⟩` is Markov
equivalent to `⟨m, w'.toBraid⟩`, then `w.integralSeifertMatrix` and `w'.integralSeifertMatrix` are
S-equivalent. -/
theorem MarkovEquiv.sEquivalent_integralSeifertMatrix {n m : ℕ}
    {w : BraidWord (n + 1)} {w' : BraidWord (m + 1)}
    (h : MarkovEquiv ⟨n, w.toBraid⟩ ⟨m, w'.toBraid⟩)
    (hw : w.UsesAllLevels) (hw' : w'.UsesAllLevels) :
    IntegralSquareMatrix.SEquivalent w.integralSeifertMatrix w'.integralSeifertMatrix := by
  have hgen : ∀ {β γ : MarkovBraid}, MarkovEquiv β γ →
      ∀ (u : BraidWord (β.predStrands + 1)) (v : BraidWord (γ.predStrands + 1)),
        u.toBraid = β.braid → v.toBraid = γ.braid →
        u.UsesAllLevels → v.UsesAllLevels →
        IntegralSquareMatrix.SEquivalent u.integralSeifertMatrix v.integralSeifertMatrix := by
    intro β γ hM
    refine hM.induction
      (motive := fun α δ ↦
        ∀ (u : BraidWord (α.predStrands + 1)) (v : BraidWord (δ.predStrands + 1)),
          u.toBraid = α.braid → v.toBraid = δ.braid →
          u.UsesAllLevels → v.UsesAllLevels →
          IntegralSquareMatrix.SEquivalent u.integralSeifertMatrix v.integralSeifertMatrix)
      (fun hm ↦ sEquivalent_of_isMarkovMove_aux hm) ?_ ?_ ?_
    · intro α u v hu hv hau hav
      exact sEquivalent_integralSeifertMatrix_of_toBraid_eq (hu.trans hv.symm) hau hav
    · intro α δ _ ih u v hu hv hau hav
      exact (ih v u hv hu hav hau).symm
    · intro α δ η _ _ ih₁ ih₂ u v hu hv hau hav
      obtain ⟨z, hz, haz⟩ := exists_toBraid_eq_and_usesAllLevels δ.braid
      exact (ih₁ u z hu hz hau haz).trans (ih₂ z v hz hv haz hav)
  exact hgen h w w' rfl rfl hw hw'
end MarkovSEquivalence

/-! ### 4. Strand-Order Flip Laws and Positive All-Level Self-Linking Formula -/

namespace BraidWord
section FlipLaws
variable {n : ℕ}

/-- Strand-order flip preserves the algebraic self-linking number of a braid word. -/
@[simp, grind =]
theorem selfLinking_flip (w : BraidWord n) : w.flip.selfLinking = w.selfLinking := by
  rw [selfLinking_def, selfLinking_def, writhe_closure_flip]

/-- For a positive braid word `w : BraidWord (n + 1)` using all `n` levels,
`w.selfLinking = #w.seifertLoops - 1`. -/
theorem IsPositive.selfLinking_of_usesAllLevels {w : BraidWord (n + 1)}
    (hp : w.IsPositive) (hu : w.UsesAllLevels) : w.selfLinking = (#w.seifertLoops : ℤ) - 1 := by
  have hlen := hu.card_seifertLoops_add; rw [hp.selfLinking]; omega

/-- Level `i` belongs to `w.flip.usedLevels` if and only if `i.rev` belongs to `w.usedLevels`. -/
theorem mem_usedLevels_flip {w : BraidWord n} {i : Fin (n - 1)} :
    i ∈ w.flip.usedLevels ↔ i.rev ∈ w.usedLevels := by
  simp only [mem_usedLevels_iff_exists_sign, flip_def, List.mem_map]
  refine ⟨fun ⟨_, ⟨a, b⟩, hab, hEq⟩ ↦ ?_, fun ⟨ε, hε⟩ ↦ ⟨ε, (i.rev, ε), hε, by simp⟩⟩
  cases hEq; exact ⟨b, by simpa using hab⟩

/-- Strand-order flip reverses the set of used generator levels via `Fin.rev`. -/
@[simp, grind =]
theorem usedLevels_flip (w : BraidWord n) : w.flip.usedLevels = w.usedLevels.image Fin.rev := by
  ext i; rw [mem_usedLevels_flip, Finset.mem_image]
  exact ⟨fun h ↦ ⟨i.rev, h, Fin.rev_rev i⟩, fun ⟨j, hj, hji⟩ ↦ by rwa [← hji, Fin.rev_rev]⟩

/-- Strand-order flip preserves and reflects all-level usage. -/
@[simp, grind =]
theorem usesAllLevels_flip (w : BraidWord n) : w.flip.UsesAllLevels ↔ w.UsesAllLevels := by
  simp only [usesAllLevels_iff_forall_mem_usedLevels, mem_usedLevels_flip]
  exact ⟨fun h i ↦ by simpa using h i.rev, fun h i ↦ h i.rev⟩

/-- Strand-order flip preserves and reflects level contiguity. -/
@[simp, grind =] theorem isLevelContiguous_flip (w : BraidWord n) :
    w.flip.IsLevelContiguous ↔ w.IsLevelContiguous := by
  simp only [isLevelContiguous_iff, mem_usedLevels_flip]
  refine ⟨fun h i j k hij hjk hi hk ↦ ?_, fun h i j k hij hjk hi hk ↦ ?_⟩
  · simpa using h (Fin.rev_le_rev.mpr hjk) (Fin.rev_le_rev.mpr hij)
      (by simpa using hk) (by simpa using hi)
  · exact h (Fin.rev_le_rev.mpr hjk) (Fin.rev_le_rev.mpr hij) hk hi

/-- Strand-order flip preserves and reflects positivity of braid words. -/
@[simp, grind =] theorem isPositive_flip (w : BraidWord n) : w.flip.IsPositive ↔ w.IsPositive := by
  simp only [isPositive_iff, flip_def, List.mem_map]
  exact ⟨fun h x hx ↦ h (x.1.rev, x.2) ⟨x, hx, rfl⟩,
    fun h y hy ↦ let ⟨x, hx, heq⟩ := hy; heq ▸ h x hx⟩

/-- Strand-order flip preserves positivity. -/
theorem IsPositive.flip {w : BraidWord n} (hw : w.IsPositive) : w.flip.IsPositive :=
  (isPositive_flip w).mpr hw

/-- Strand-order flip preserves and reflects negativity of braid words. -/
@[simp, grind =]
theorem isNegative_flip_iff (w : BraidWord n) : w.flip.IsNegative ↔ w.IsNegative := by
  simp only [isNegative_iff, flip_def, List.mem_map]
  exact ⟨fun h x hx ↦ h (x.1.rev, x.2) ⟨x, hx, rfl⟩,
    fun h y hy ↦ let ⟨x, hx, heq⟩ := hy; heq ▸ h x hx⟩

/-- Strand-order flip preserves negativity. -/
theorem IsNegative.flip {w : BraidWord n} (hw : w.IsNegative) : w.flip.IsNegative :=
  (isNegative_flip_iff w).mpr hw

/-- Strand-order flip preserves and reflects homogeneity of braid words. -/
@[simp, grind =]
theorem isHomogeneous_flip_iff (w : BraidWord n) : w.flip.IsHomogeneous ↔ w.IsHomogeneous := by
  simp only [isHomogeneous_iff, flip_def, List.mem_map]
  refine ⟨fun h x hx y hy hxy ↦ h (x.1.rev, x.2) ⟨x, hx, rfl⟩ (y.1.rev, y.2) ⟨y, hy, rfl⟩
      (congrArg Fin.rev hxy), ?_⟩
  intro h a ha b hb hab; obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
  exact h x hx y hy (Fin.rev_injective hab)

/-- Strand-order flip preserves homogeneity. -/
theorem IsHomogeneous.flip {w : BraidWord n} (hw : w.IsHomogeneous) : w.flip.IsHomogeneous :=
  (isHomogeneous_flip_iff w).mpr hw

private theorem neg_one_pow_rev (i : Fin (n - 1)) :
    (-1 : ℤˣ) ^ (i.rev : ℕ) * (-1 : ℤˣ) ^ (n - 2) = (-1 : ℤˣ) ^ (i : ℕ) := by
  have hi := i.isLt
  have hsum : (i.rev : ℕ) + (n - 2) = 2 * (n - 2 - (i : ℕ)) + (i : ℕ) := by
    rw [Fin.val_rev]; omega
  rw [← pow_add, hsum, pow_add, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, one_mul]

/-- Strand-order flip preserves and reflects alternation of braid words. -/
@[simp, grind =]
theorem isAlternating_flip_iff (w : BraidWord n) : w.flip.IsAlternating ↔ w.IsAlternating := by
  have haux {v : BraidWord n} (hv : v.IsAlternating) : v.flip.IsAlternating := by
    obtain ⟨η, hη⟩ := isAlternating_iff.mp hv
    rw [isAlternating_iff, flip_def]
    refine ⟨(-1 : ℤˣ) ^ (n - 2) * η, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [hη x hx, ← mul_assoc, neg_one_pow_rev]
  exact ⟨fun h ↦ by simpa only [flip_flip] using haux h, haux⟩

/-- Strand-order flip preserves alternation. -/
theorem IsAlternating.flip {w : BraidWord n} (hw : w.IsAlternating) : w.flip.IsAlternating :=
  (isAlternating_flip_iff w).mpr hw
end FlipLaws
end BraidWord

namespace MarkovBraid
open PaperLib.MarkovBraid
/-- Strand-order flip preserves the algebraic self-linking number of a Markov braid. -/
@[simp, grind =]
theorem selfLinking_flip (β : MarkovBraid) : selfLinking β.flip = selfLinking β := by
  rcases β with ⟨n, b⟩
  rw [flip_mk, selfLinking_mk, selfLinking_mk, PaperLib.BraidGroup.writhe_def,
    PaperLib.BraidGroup.writhe_def, BraidGroup.exponentSum_flip]
end MarkovBraid

/-! ### 5. Stallings Non-Splittability and Complexity Minimality for Homogeneous Braids -/

namespace BraidWord
open BraidGroup Matrix
section StallingsMarkov
variable {n : ℕ}

/-- When `w : BraidWord (n + 1)` uses all `n` levels, its corrected word Conway polynomial agrees
with `w.seifertMatrix.conwayPolynomial`. -/
theorem UsesAllLevels.conwayPolynomial_eq {w : BraidWord (n + 1)} (hu : w.UsesAllLevels) :
    w.conwayPolynomial = w.seifertMatrix.conwayPolynomial :=
  conwayPolynomial_of_forall w (usesAllLevels_iff.mp hu)

/-- When `w : BraidWord (n + 1)` omits at least one generator level, `w.conwayPolynomial = 0`. -/
theorem conwayPolynomial_eq_zero_of_not_usesAllLevels {w : BraidWord (n + 1)}
    (hu : ¬ w.UsesAllLevels) : w.conwayPolynomial = 0 := by
  rw [usesAllLevels_iff] at hu; push Not at hu; obtain ⟨i, hi⟩ := hu
  exact conwayPolynomial_of_not_exists w i fun ⟨x, hx, hxi⟩ ↦ hi x hx hxi

/-- For a homogeneous braid word `w : BraidWord (n + 1)` using all `n` levels, the Markov Conway
polynomial of `⟨n, w.toBraid⟩` is nonzero. -/
theorem IsHomogeneous.markov_conwayPolynomial_ne_zero {w : BraidWord (n + 1)}
    (hw : w.IsHomogeneous) (hu : w.UsesAllLevels) :
    (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial ≠ 0 := by
  rw [MarkovBraid.conwayPolynomial_mk, hu.conwayPolynomial_eq]
  exact hw.conwayPolynomial_seifertMatrix_ne_zero

/-- For a homogeneous braid word `w : BraidWord (n + 1)` using all `n` levels, the `natDegree` of
`(⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial` equals `#w.seifertLoops`. -/
theorem IsHomogeneous.natDegree_markov_conwayPolynomial {w : BraidWord (n + 1)}
    (hw : w.IsHomogeneous) (hu : w.UsesAllLevels) :
    (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial.natDegree = #w.seifertLoops := by
  rw [MarkovBraid.conwayPolynomial_mk, hu.conwayPolynomial_eq,
    hw.natDegree_conwayPolynomial_seifertMatrix]

/-- For a homogeneous braid word `w : BraidWord (n + 1)` using all `n` levels, the `natDegree` of
`(⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial` equals `w.length - n`. -/
theorem IsHomogeneous.natDegree_markov_conwayPolynomial_eq_sub {w : BraidWord (n + 1)}
    (hw : w.IsHomogeneous) (hu : w.UsesAllLevels) :
    (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial.natDegree = w.length - n := by
  rw [hw.natDegree_markov_conwayPolynomial hu, hu.card_seifertLoops]

/-- For a homogeneous braid word `w : BraidWord (n + 1)` using all `n` levels, the `degree` of
`(⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial` equals `#w.seifertLoops`. -/
theorem IsHomogeneous.degree_markov_conwayPolynomial {w : BraidWord (n + 1)}
    (hw : w.IsHomogeneous) (hu : w.UsesAllLevels) :
    (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial.degree = #w.seifertLoops := by
  rw [MarkovBraid.conwayPolynomial_mk, hu.conwayPolynomial_eq,
    hw.degree_conwayPolynomial_seifertMatrix]

/-- For a homogeneous braid word `w : BraidWord (n + 1)` using all `n` levels, the `degree` of
`(⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial` equals `((w.length - n : ℕ) : WithBot ℕ)`. -/
theorem IsHomogeneous.degree_markov_conwayPolynomial_eq_sub {w : BraidWord (n + 1)}
    (hw : w.IsHomogeneous) (hu : w.UsesAllLevels) :
    (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial.degree = ((w.length - n : ℕ) : WithBot ℕ) := by
  rw [hw.degree_markov_conwayPolynomial hu, hu.card_seifertLoops]

/-- For a homogeneous braid word `w : BraidWord (n + 1)` using all `n` levels, the leading
coefficient of `(⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial` is a unit of `ℤ`. -/
theorem IsHomogeneous.isUnit_leadingCoeff_markov_conwayPolynomial {w : BraidWord (n + 1)}
    (hw : w.IsHomogeneous) (hu : w.UsesAllLevels) :
    IsUnit (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial.leadingCoeff := by
  rw [MarkovBraid.conwayPolynomial_mk, hu.conwayPolynomial_eq]
  exact hw.isUnit_leadingCoeff_conwayPolynomial_seifertMatrix

/-- For a homogeneous braid word `w : BraidWord (n + 1)` using all `n` levels, the leading
coefficient of `(⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial` is `1` or `-1`. -/
theorem IsHomogeneous.leadingCoeff_markov_conwayPolynomial_eq_one_or_neg_one
    {w : BraidWord (n + 1)} (hw : w.IsHomogeneous) (hu : w.UsesAllLevels) :
    (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial.leadingCoeff = 1 ∨
      (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial.leadingCoeff = -1 :=
  Int.isUnit_iff.mp (hw.isUnit_leadingCoeff_markov_conwayPolynomial hu)

/-- For a positive braid word `w : BraidWord (n + 1)` using all `n` levels, the Markov Conway
polynomial `(⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial` is monic. -/
theorem IsPositive.monic_markov_conwayPolynomial {w : BraidWord (n + 1)}
    (hp : w.IsPositive) (hu : w.UsesAllLevels) :
    (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial.Monic := by
  rw [MarkovBraid.conwayPolynomial_mk, hu.conwayPolynomial_eq]
  exact hp.monic_conwayPolynomial_seifertMatrix

/-- **Markov level-completeness for homogeneous braids**: if `w : BraidWord (n + 1)` is homogeneous
and uses all `n` levels, then any braid word `w' : BraidWord (m + 1)` Markov equivalent to `w`
must use all `m` levels. -/
theorem IsHomogeneous.usesAllLevels_of_markovEquiv {m : ℕ}
    {w : BraidWord (n + 1)} {w' : BraidWord (m + 1)}
    (hw : w.IsHomogeneous) (hu : w.UsesAllLevels)
    (hM : MarkovEquiv ⟨n, w.toBraid⟩ ⟨m, w'.toBraid⟩) : w'.UsesAllLevels := by
  by_contra hnot
  have hzero : (⟨m, w'.toBraid⟩ : MarkovBraid).conwayPolynomial = 0 := by
    rw [MarkovBraid.conwayPolynomial_mk, conwayPolynomial_eq_zero_of_not_usesAllLevels hnot]
  exact hw.markov_conwayPolynomial_ne_zero hu (hM.conwayPolynomial_eq.trans hzero)

/-- **Stallings Markov non-splittability**: a homogeneous braid word `w : BraidWord (n + 1)` using
all `n` levels is never Markov equivalent to a strand-included braid `⟨k + 1, strandIncl b⟩`. -/
theorem IsHomogeneous.not_markovEquiv_strandIncl {w : BraidWord (n + 1)}
    (hw : w.IsHomogeneous) (hu : w.UsesAllLevels) (k : ℕ) (b : BraidGroup (k + 1)) :
    ¬ MarkovEquiv ⟨n, w.toBraid⟩ ⟨k + 1, BraidGroup.strandIncl b⟩ := by
  intro hM
  have hzero := hM.conwayPolynomial_eq
  rw [MarkovBraid.conwayPolynomial_strandIncl] at hzero
  exact hw.markov_conwayPolynomial_ne_zero hu hzero

/-- **Homology-rank minimality for homogeneous braids**: a homogeneous braid word
`w : BraidWord (n + 1)` using all `n` levels minimizes `#seifertLoops` across its entire Markov
equivalence class. -/
theorem IsHomogeneous.card_seifertLoops_le_of_markovEquiv {m : ℕ}
    {w : BraidWord (n + 1)} {w' : BraidWord (m + 1)}
    (hw : w.IsHomogeneous) (hu : w.UsesAllLevels)
    (hM : MarkovEquiv ⟨n, w.toBraid⟩ ⟨m, w'.toBraid⟩) : #w.seifertLoops ≤ #w'.seifertLoops := by
  have hu' : w'.UsesAllLevels := hw.usesAllLevels_of_markovEquiv hu hM
  have heq : w.seifertMatrix.conwayPolynomial = w'.seifertMatrix.conwayPolynomial := by
    simpa only [MarkovBraid.conwayPolynomial_mk, hu.conwayPolynomial_eq,
      hu'.conwayPolynomial_eq] using hM.conwayPolynomial_eq
  calc #w.seifertLoops
      = w.seifertMatrix.conwayPolynomial.natDegree :=
        (hw.natDegree_conwayPolynomial_seifertMatrix).symm
    _ = w'.seifertMatrix.conwayPolynomial.natDegree := by rw [heq]
    _ ≤ Fintype.card w'.seifertLoops := w'.seifertMatrix.natDegree_conwayPolynomial_le
    _ = #w'.seifertLoops := Fintype.card_coe _

/-- **Length–strand complexity minimality for homogeneous braids**: if `w : BraidWord (n + 1)` is
homogeneous and uses all `n` levels, and `w' : BraidWord (m + 1)` is Markov equivalent to `w`, then
`w.length + m ≤ w'.length + n`. -/
theorem IsHomogeneous.length_add_le_of_markovEquiv {m : ℕ}
    {w : BraidWord (n + 1)} {w' : BraidWord (m + 1)}
    (hw : w.IsHomogeneous) (hu : w.UsesAllLevels)
    (hM : MarkovEquiv ⟨n, w.toBraid⟩ ⟨m, w'.toBraid⟩) : w.length + m ≤ w'.length + n := by
  have hu' : w'.UsesAllLevels := hw.usesAllLevels_of_markovEquiv hu hM
  have hle := hw.card_seifertLoops_le_of_markovEquiv hu hM
  have h1 := hu.card_seifertLoops_add
  have h2 := hu'.card_seifertLoops_add
  omega
end StallingsMarkov
end BraidWord
end TauCeti
