module

public import PaperLib.RepresentationTheory.Braid.LawrenceKrammer.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.RepresentationTheory.Basic

/-!
# Braid Relations, Cubic Factorization, and the Lawrence–Krammer–Bigelow Representation

This module proves that the elementary Lawrence–Krammer–Bigelow (LKB) matrices
`TauCeti.BraidGroup.krammerMatrix` satisfy the distant-commutation and Artin braid relations and
the universal cubic factorization `(K_i - I)(K_i + q I)(K_i - t q^2 I) = 0` over an arbitrary
commutative ring, derives their explicit polynomial inverse for unit parameters `q, t : Rˣ`, and
constructs the resulting `GL` and module representations `TauCeti.BraidGroup.krammerRep` and
`TauCeti.BraidGroup.krammerModuleRep`.

## Main declarations

- `TauCeti.BraidGroup.strandPair_rel_cases`: exhaustive case decomposition of a strictly ordered
  strand pair `(j, k)` relative to `{strand i, strandSucc i}`.
- `TauCeti.BraidGroup.krammerMatrix_mul_comm`, `TauCeti.BraidGroup.krammerMatrix_braid`:
  distant-commutation and Artin braid relations for `krammerMatrix` over arbitrary commutative
  rings.
- `TauCeti.BraidGroup.krammerMatrix_cubic`, `TauCeti.BraidGroup.krammerMatrix_pow_three`:
  universal cubic factorization `(K_i - I)(K_i + q I)(K_i - t q^2 I) = 0` and its expanded
  polynomial identity.
- `TauCeti.BraidGroup.krammerInvMatrix`, `TauCeti.BraidGroup.krammerMatrix_mul_krammerInvMatrix`,
  `TauCeti.BraidGroup.krammerInvMatrix_mul_krammerMatrix`, `TauCeti.BraidGroup.inv_krammerMatrix`,
  `TauCeti.BraidGroup.krammerGL`:
  explicit polynomial unit inverse and elementary `GL (StrandPair n) R` operators.
- `TauCeti.BraidGroup.krammerRep`, `TauCeti.BraidGroup.eq_krammerRep_of_sigma`,
  `TauCeti.BraidGroup.krammerModuleRep`:
  universal `GL` and module representations of `TauCeti.BraidGroup n`.

## References

* Valeriy G. Bardakov, Nafaa Chbili, Tatyana A. Kozlovskaya, *Extensions of braid group
  representations to the monoid of singular braids*, arXiv:2403.00516 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace TauCeti.BraidGroup

/-! ### 3. Braid Relations, Cubic Factorization, Invertibility, and Representation -/

section BraidAndCubic

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Exhaustive relative-position case split of a strictly ordered strand pair `(j, k)` with
`j < k` against the adjacent pair `(strand i, strandSucc i)`. -/
theorem strandPair_rel_cases {n : ℕ} (i : Fin (n - 1)) {j k : Fin n} (hjk : j < k) :
    (j < strand i ∧ (k < strand i ∨ k = strand i ∨ k = strandSucc i ∨ strandSucc i < k))
      ∨ (j = strand i ∧ (k = strandSucc i ∨ strandSucc i < k))
      ∨ j = strandSucc i ∨ strandSucc i < j := by
  simp only [Fin.lt_def, Fin.ext_iff, val_strand, val_strandSucc] at hjk ⊢; omega

private theorem ext_of_mulVec_single_pair {M N : Matrix (StrandPair n) (StrandPair n) R}
    (h : ∀ (x y : Fin n) (hxy : x < y),
      M *ᵥ Pi.single (StrandPair.mk' x y hxy) 1 =
        N *ᵥ Pi.single (StrandPair.mk' x y hxy) 1) : M = N := by
  ext r ⟨⟨x, y⟩, hxy⟩
  rw [← StrandPair.mk'_def]
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (h x y hxy) r

/-- Disjointness evaluation of `krammerVec q t i` on `StrandPair.mk' x y hxy`. -/
@[grind =]
theorem krammerVec_mk'_disjoint (q t : R) (i : Fin (n - 1)) {x y : Fin n} (hxy : x < y)
    (h : y < strand i ∨ strandSucc i < x) :
    krammerVec q t i (StrandPair.mk' x y hxy) = Pi.single (StrandPair.mk' x y hxy) 1 :=
  krammerVec_of_disjoint q t i (p := StrandPair.mk' x y hxy) h

/-- Left-touching lower strand evaluation of `krammerVec q t i` on `StrandPair.mk' x y hxy`. -/
@[grind =]
theorem krammerVec_mk'_lt_eq_strand (q t : R) (i : Fin (n - 1)) {x y : Fin n}
    (hxy : x < y) (hy : y = strand i) :
    krammerVec q t i (StrandPair.mk' x y hxy) =
      (1 - q) • Pi.single (StrandPair.mk' x y hxy) 1 +
        q • Pi.single (StrandPair.mk' x (strandSucc i)
          ((hy ▸ hxy).trans (strand_lt_strandSucc i))) 1 :=
  krammerVec_of_lt_eq_strand q t i (p := StrandPair.mk' x y hxy) hy

/-- Left-touching upper strand evaluation of `krammerVec q t i` on `StrandPair.mk' x y hxy`. -/
@[grind =]
theorem krammerVec_mk'_lt_eq_strandSucc (q t : R) (i : Fin (n - 1)) {x y : Fin n}
    (hxy : x < y) (hx : x < strand i) (hy : y = strandSucc i) :
    krammerVec q t i (StrandPair.mk' x y hxy) =
      Pi.single (StrandPair.mk' x (strand i) hx) 1 +
        (t * q * (q - 1)) • Pi.single (adjPair i) 1 :=
  krammerVec_of_lt_eq_strandSucc q t i (p := StrandPair.mk' x y hxy) hx hy

/-- Right-touching lower strand evaluation of `krammerVec q t i` on `StrandPair.mk' x y hxy`. -/
@[grind =]
theorem krammerVec_mk'_eq_strand_lt (q t : R) (i : Fin (n - 1)) {x y : Fin n}
    (hxy : x < y) (hx : x = strand i) (hy : strandSucc i < y) :
    krammerVec q t i (StrandPair.mk' x y hxy) =
      Pi.single (StrandPair.mk' (strandSucc i) y hy) 1 +
        (t * q * (q - 1)) • Pi.single (adjPair i) 1 :=
  krammerVec_of_eq_strand_lt q t i (p := StrandPair.mk' x y hxy) hx hy

/-- Right-touching upper strand evaluation of `krammerVec q t i` on `StrandPair.mk' x y hxy`. -/
@[grind =]
theorem krammerVec_mk'_eq_strandSucc_lt (q t : R) (i : Fin (n - 1)) {x y : Fin n}
    (hxy : x < y) (hx : x = strandSucc i) :
    krammerVec q t i (StrandPair.mk' x y hxy) =
      q • Pi.single (StrandPair.mk' (strand i) y
          ((strand_lt_strandSucc i).trans (hx ▸ hxy))) 1 +
        (1 - q) • Pi.single (StrandPair.mk' x y hxy) 1 :=
  krammerVec_of_eq_strandSucc_lt q t i (p := StrandPair.mk' x y hxy) hx

/-- Straddling evaluation of `krammerVec q t i` on `StrandPair.mk' x y hxy`. -/
@[grind =]
theorem krammerVec_mk'_straddle (q t : R) (i : Fin (n - 1)) {x y : Fin n}
    (hxy : x < y) (hx : x < strand i) (hy : strandSucc i < y) :
    krammerVec q t i (StrandPair.mk' x y hxy) =
      Pi.single (StrandPair.mk' x y hxy) 1 + (t * (q - 1) ^ 2) • Pi.single (adjPair i) 1 :=
  krammerVec_of_straddle q t i (p := StrandPair.mk' x y hxy) hx hy

private theorem krammerMatrix_mulVec_eq_self_of_supp (q t : R) (k : Fin (n - 1))
    {v : StrandPair n → R}
    (hv : ∀ p : StrandPair n, v p ≠ 0 → p.val.2 < strand k ∨ strandSucc k < p.val.1) :
    krammerMatrix q t k *ᵥ v = v := by
  have hvsum : v = ∑ p : StrandPair n, v p • Pi.single p 1 := by ext r; simp [Pi.single_apply]
  rw [hvsum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : v p = 0
  · simp [hp]
  · rw [Matrix.mulVec_smul, krammerMatrix_mulVec_single, krammerVec_of_disjoint q t k (hv p hp)]

private theorem single_mk'_eq_zero_of_snd {a b : Fin n} (hab : a < b) {r : StrandPair n}
    {s : Fin n} (hb : b < s) (hr : ¬ r.val.2 < s) :
    (Pi.single (StrandPair.mk' a b hab) 1 : StrandPair n → R) r = 0 :=
  Pi.single_eq_of_ne (fun heq ↦ hr (by rw [heq, StrandPair.mk'_snd]; exact hb)) 1

private theorem single_mk'_eq_zero_of_fst {a b : Fin n} (hab : a < b) {r : StrandPair n}
    {s : Fin n} (ha : s < a) (hr : ¬ s < r.val.1) :
    (Pi.single (StrandPair.mk' a b hab) 1 : StrandPair n → R) r = 0 :=
  Pi.single_eq_of_ne (fun heq ↦ hr (by rw [heq, StrandPair.mk'_fst]; exact ha)) 1

private theorem krammerVec_supp_lt (q t : R) {i j : Fin (n - 1)} (hij : strandSucc i < strand j)
    {p r : StrandPair n} (hp : p.val.2 < strand j) (hr : krammerVec q t i p r ≠ 0) :
    r.val.2 < strand j := by
  by_contra hge
  have hne_p : r ≠ p := fun heq ↦ hge (heq ▸ hp)
  have hne_adj : r ≠ adjPair i := fun heq ↦ hge (by rw [heq, adjPair_snd]; exact hij)
  apply hr
  rw [krammerVec_def]
  split_ifs
  · exact Pi.single_eq_of_ne hne_p 1
  · simp [Pi.single_eq_of_ne hne_p, single_mk'_eq_zero_of_snd _ hij hge]
  · simp [single_mk'_eq_zero_of_snd _ ((strand_lt_strandSucc i).trans hij) hge,
      Pi.single_eq_of_ne hne_adj]
  · simp [Pi.single_eq_of_ne hne_p, Pi.single_eq_of_ne hne_adj]
  · simp [Pi.single_eq_of_ne hne_adj]
  · simp [single_mk'_eq_zero_of_snd _ hp hge, Pi.single_eq_of_ne hne_adj]
  · simp [single_mk'_eq_zero_of_snd _ hp hge, Pi.single_eq_of_ne hne_p]
  · exact Pi.single_eq_of_ne hne_p 1

private theorem krammerVec_supp_gt (q t : R) {i j : Fin (n - 1)} (hij : strandSucc i < strand j)
    {p r : StrandPair n} (hp : strandSucc i < p.val.1) (hr : krammerVec q t j p r ≠ 0) :
    strandSucc i < r.val.1 := by
  by_contra hle
  have hne_p : r ≠ p := fun heq ↦ hle (heq ▸ hp)
  have hne_adj : r ≠ adjPair j := fun heq ↦ hle (by rw [heq, adjPair_fst]; exact hij)
  apply hr
  rw [krammerVec_def]
  split_ifs
  · exact Pi.single_eq_of_ne hne_p 1
  · simp [Pi.single_eq_of_ne hne_p, single_mk'_eq_zero_of_fst _ hp hle]
  · simp [single_mk'_eq_zero_of_fst _ hp hle, Pi.single_eq_of_ne hne_adj]
  · simp [Pi.single_eq_of_ne hne_p, Pi.single_eq_of_ne hne_adj]
  · simp [Pi.single_eq_of_ne hne_adj]
  · simp [single_mk'_eq_zero_of_fst _ (hij.trans (strand_lt_strandSucc j)) hle,
      Pi.single_eq_of_ne hne_adj]
  · simp [single_mk'_eq_zero_of_fst _ hij hle, Pi.single_eq_of_ne hne_p]
  · exact Pi.single_eq_of_ne hne_p 1

/-- Distant elementary Lawrence–Krammer–Bigelow matrices commute over any commutative ring. -/
theorem krammerMatrix_mul_comm (q t : R) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    krammerMatrix q t i * krammerMatrix q t j = krammerMatrix q t j * krammerMatrix q t i := by
  suffices hfwd : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j →
      krammerMatrix q t i * krammerMatrix q t j = krammerMatrix q t j * krammerMatrix q t i by
    rcases h with hij | hji
    · exact hfwd hij
    · exact (hfwd hji).symm
  intro i j hij
  have hij_lt : strandSucc i < strand j := by rw [Fin.lt_def, val_strandSucc, val_strand]; omega
  apply ext_of_mulVec_single_pair
  intro x y hxy
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  by_cases hy : y < strand j
  · rw [krammerMatrix_mulVec_single, krammerVec_mk'_disjoint q t j hxy (Or.inl hy),
      krammerMatrix_mulVec_single]
    exact (krammerMatrix_mulVec_eq_self_of_supp q t j fun r hr ↦
      Or.inl (krammerVec_supp_lt q t hij_lt hy hr)).symm
  by_cases hx : strandSucc i < x
  · rw [krammerMatrix_mulVec_single, krammerMatrix_mulVec_single (q := q) (t := t) i,
      krammerVec_mk'_disjoint q t i hxy (Or.inr hx), krammerMatrix_mulVec_single]
    exact krammerMatrix_mulVec_eq_self_of_supp q t i fun r hr ↦
      Or.inr (krammerVec_supp_gt q t hij_lt hx hr)
  have hx_cases : x < strand i ∨ x = strand i ∨ x = strandSucc i := by
    simp only [Fin.lt_def, Fin.ext_iff, val_strand, val_strandSucc] at hx ⊢; omega
  have hy_cases : y = strand j ∨ y = strandSucc j ∨ strandSucc j < y := by
    simp only [Fin.lt_def, Fin.ext_iff, val_strand, val_strandSucc] at hy ⊢; omega
  have hadj_ij : krammerVec q t i (adjPair j) = Pi.single (adjPair j) 1 :=
    krammerVec_of_disjoint q t i (Or.inr hij_lt)
  have hadj_ji : krammerVec q t j (adjPair i) = Pi.single (adjPair i) 1 :=
    krammerVec_of_disjoint q t j (Or.inl hij_lt)
  have hi_lt_j : strand i < strand j := (strand_lt_strandSucc i).trans hij_lt
  have hi_lt_j1 : strand i < strandSucc j := hi_lt_j.trans (strand_lt_strandSucc j)
  have hi1_lt_j1 : strandSucc i < strandSucc j := hij_lt.trans (strand_lt_strandSucc j)
  rcases hx_cases with hxi | rfl | rfl <;> rcases hy_cases with rfl | rfl | hyj
  · simp only [krammerMatrix_mulVec_single, krammerVec_mk'_lt_eq_strand q t j _ rfl,
      krammerVec_mk'_straddle q t i _ hxi hij_lt, krammerVec_mk'_straddle q t i _ hxi hi1_lt_j1,
      Matrix.mulVec_add, Matrix.mulVec_smul, hadj_ji]; module
  · simp only [krammerMatrix_mulVec_single,
      krammerVec_mk'_lt_eq_strandSucc q t j _ (hxi.trans hi_lt_j) rfl,
      krammerVec_mk'_straddle q t i _ hxi hij_lt, krammerVec_mk'_straddle q t i _ hxi hi1_lt_j1,
      Matrix.mulVec_add, Matrix.mulVec_smul, hadj_ij, hadj_ji]; module
  · simp only [krammerMatrix_mulVec_single, krammerVec_mk'_straddle q t j _ (hxi.trans hi_lt_j) hyj,
      krammerVec_mk'_straddle q t i _ hxi (hi1_lt_j1.trans hyj),
      Matrix.mulVec_add, Matrix.mulVec_smul, hadj_ij, hadj_ji]; module
  · simp only [krammerMatrix_mulVec_single, krammerVec_mk'_lt_eq_strand q t j _ rfl,
      krammerVec_mk'_eq_strand_lt q t i _ rfl hij_lt,
      krammerVec_mk'_eq_strand_lt q t i _ rfl hi1_lt_j1,
      Matrix.mulVec_add, Matrix.mulVec_smul, hadj_ji]; module
  · simp only [krammerMatrix_mulVec_single, krammerVec_mk'_lt_eq_strandSucc q t j _ hi_lt_j rfl,
      krammerVec_mk'_lt_eq_strandSucc q t j _ hij_lt rfl,
      krammerVec_mk'_eq_strand_lt q t i _ rfl hij_lt,
      krammerVec_mk'_eq_strand_lt q t i _ rfl hi1_lt_j1,
      Matrix.mulVec_add, Matrix.mulVec_smul, hadj_ij, hadj_ji]; module
  · simp only [krammerMatrix_mulVec_single, krammerVec_mk'_straddle q t j _ hi_lt_j hyj,
      krammerVec_mk'_straddle q t j _ hij_lt hyj,
      krammerVec_mk'_eq_strand_lt q t i _ rfl (hi1_lt_j1.trans hyj),
      Matrix.mulVec_add, Matrix.mulVec_smul, hadj_ij, hadj_ji]; module
  · simp only [krammerMatrix_mulVec_single, krammerVec_mk'_lt_eq_strand q t j _ rfl,
      krammerVec_mk'_eq_strandSucc_lt q t i _ rfl, Matrix.mulVec_add, Matrix.mulVec_smul]; module
  · simp only [krammerMatrix_mulVec_single, krammerVec_mk'_lt_eq_strandSucc q t j _ hij_lt rfl,
      krammerVec_mk'_lt_eq_strandSucc q t j _ hi_lt_j rfl,
      krammerVec_mk'_eq_strandSucc_lt q t i _ rfl,
      Matrix.mulVec_add, Matrix.mulVec_smul, hadj_ij]; module
  · simp only [krammerMatrix_mulVec_single, krammerVec_mk'_straddle q t j _ hij_lt hyj,
      krammerVec_mk'_straddle q t j _ hi_lt_j hyj,
      krammerVec_mk'_eq_strandSucc_lt q t i _ rfl,
      Matrix.mulVec_add, Matrix.mulVec_smul, hadj_ij]; module

private theorem krammerVec_adj_succ_adjPair_right (q t : R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) (h : strandSucc i < strandSucc j) :
    krammerVec q t j (StrandPair.mk' (strandSucc i) (strandSucc j) h) =
      (t * q ^ 2) • Pi.single (StrandPair.mk' (strandSucc i) (strandSucc j)
        (strand_eq_strandSucc_of_succ hij ▸ strand_lt_strandSucc j)) 1 := by
  have hadj : adjPair j = StrandPair.mk' (strandSucc i) (strandSucc j)
      (strand_eq_strandSucc_of_succ hij ▸ strand_lt_strandSucc j) :=
    StrandPair.ext (strand_eq_strandSucc_of_succ hij) rfl
  rw [show StrandPair.mk' (strandSucc i) (strandSucc j) h = adjPair j from hadj.symm,
    krammerVec_adjPair, hadj]

private theorem krammerVec_adj_succ_adjPair_left (q t : R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) :
    krammerVec q t j (adjPair i) =
      (1 - q) • Pi.single (adjPair i) 1 +
        q • Pi.single (StrandPair.mk' (strand i) (strandSucc j)
          ((strand_lt_strandSucc i).trans
            (strand_eq_strandSucc_of_succ hij ▸ strand_lt_strandSucc j))) 1 := by
  rw [adjPair_def]
  exact krammerVec_mk'_lt_eq_strand q t j (strand_lt_strandSucc i)
    (strand_eq_strandSucc_of_succ hij).symm

private theorem krammerVec_adj_succ_span (q t : R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) (h : strand i < strandSucc j) :
    krammerVec q t j (StrandPair.mk' (strand i) (strandSucc j) h) =
      Pi.single (adjPair i) 1 +
        (t * q * (q - 1)) • Pi.single (StrandPair.mk' (strandSucc i) (strandSucc j)
          (strand_eq_strandSucc_of_succ hij ▸ strand_lt_strandSucc j)) 1 := by
  have hji_eq : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hs0j : strand i < strand j := hji_eq ▸ strand_lt_strandSucc i
  have h₁ := krammerVec_mk'_lt_eq_strandSucc q t j h hs0j rfl
  have heq : StrandPair.mk' (strand i) (strand j) hs0j = adjPair i := StrandPair.ext rfl hji_eq
  have hadj : adjPair j = StrandPair.mk' (strandSucc i) (strandSucc j)
      (hji_eq ▸ strand_lt_strandSucc j) := StrandPair.ext hji_eq rfl
  rwa [heq, hadj] at h₁

private theorem krammerMatrix_braid_of_fst_lt (q t : R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) {x y : Fin n} (hxy : x < y) (hx0 : x < strand i) :
    (krammerMatrix q t i * krammerMatrix q t j * krammerMatrix q t i) *ᵥ
        Pi.single (StrandPair.mk' x y hxy) 1 =
      (krammerMatrix q t j * krammerMatrix q t i * krammerMatrix q t j) *ᵥ
        Pi.single (StrandPair.mk' x y hxy) 1 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hji_eq : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hs01 : strand i < strandSucc i := strand_lt_strandSucc i
  have hs12 : strandSucc i < strandSucc j := hji_eq ▸ strand_lt_strandSucc j
  have hs02 : strand i < strandSucc j := hs01.trans hs12
  have hs0j : strand i < strand j := hji_eq ▸ hs01
  have hxj : x < strand j := hx0.trans hs0j
  have h_adj_j_eq : adjPair j = StrandPair.mk' (strandSucc i) (strandSucc j) hs12 :=
    StrandPair.ext hji_eq rfl
  have hKi1 : ∀ h, krammerVec q t i (StrandPair.mk' x (strand i) h) =
      (1 - q) • Pi.single (StrandPair.mk' x (strand i) hx0) 1 +
        q • Pi.single (StrandPair.mk' x (strandSucc i) (hx0.trans hs01)) 1 :=
    fun h ↦ krammerVec_mk'_lt_eq_strand q t i h rfl
  have hKi2 : ∀ h, krammerVec q t i (StrandPair.mk' x (strandSucc i) h) =
      Pi.single (StrandPair.mk' x (strand i) hx0) 1 +
        (t * q * (q - 1)) • Pi.single (adjPair i) 1 :=
    fun h ↦ krammerVec_mk'_lt_eq_strandSucc q t i h hx0 rfl
  have hKi3 : ∀ h, krammerVec q t i (StrandPair.mk' x (strandSucc j) h) =
      Pi.single (StrandPair.mk' x (strandSucc j) (hx0.trans hs02)) 1 +
        (t * (q - 1) ^ 2) • Pi.single (adjPair i) 1 :=
    fun h ↦ krammerVec_mk'_straddle q t i h hx0 hs12
  have hKj1 : ∀ h, krammerVec q t j (StrandPair.mk' x (strand i) h) =
      Pi.single (StrandPair.mk' x (strand i) hx0) 1 :=
    fun h ↦ krammerVec_mk'_disjoint q t j h (Or.inl hs0j)
  have hKj2 : ∀ h, krammerVec q t j (StrandPair.mk' x (strandSucc i) h) =
      (1 - q) • Pi.single (StrandPair.mk' x (strandSucc i) (hx0.trans hs01)) 1 +
        q • Pi.single (StrandPair.mk' x (strandSucc j) (hx0.trans hs02)) 1 :=
    fun h ↦ krammerVec_mk'_lt_eq_strand q t j h hji_eq.symm
  have hKj3 : ∀ h, krammerVec q t j (StrandPair.mk' x (strandSucc j) h) =
      Pi.single (StrandPair.mk' x (strandSucc i) (hx0.trans hs01)) 1 +
        (t * q * (q - 1)) • Pi.single (StrandPair.mk' (strandSucc i) (strandSucc j) hs12) 1 := by
    intro h; have h₁ := krammerVec_mk'_lt_eq_strandSucc q t j h hxj rfl
    have heq : StrandPair.mk' x (strand j) hxj =
      StrandPair.mk' x (strandSucc i) (hx0.trans hs01) := StrandPair.ext rfl hji_eq
    rwa [heq, h_adj_j_eq] at h₁
  have hy_cases : y < strand i ∨ y = strand i ∨ y = strandSucc i ∨ y = strandSucc j ∨
      strandSucc j < y := by
    simp only [Fin.lt_def, Fin.ext_iff, val_strand, val_strandSucc] at hij ⊢; omega
  rcases hy_cases with hy0 | rfl | rfl | rfl | hy2
  · simp only [krammerMatrix_mulVec_single, krammerVec_mk'_disjoint q t i hxy (Or.inl hy0),
      krammerVec_mk'_disjoint q t j hxy (Or.inl (hy0.trans hs0j))]
  · simp only [krammerMatrix_mulVec_single, Matrix.mulVec_add, Matrix.mulVec_smul,
      hKi1, hKi2, hKi3, hKj1, hKj2]; module
  · simp only [krammerMatrix_mulVec_single, Matrix.mulVec_add, Matrix.mulVec_smul,
      hKi1, hKi2, hKi3, hKj1, hKj2, hKj3, krammerVec_adjPair q t i,
      krammerVec_adj_succ_adjPair_left q t hij,
      fun h ↦ krammerVec_mk'_eq_strand_lt q t i h rfl hs12]; module
  · simp only [krammerMatrix_mulVec_single, Matrix.mulVec_add, Matrix.mulVec_smul,
      hKi2, hKi3, hKj1, hKj3, krammerVec_adjPair q t i,
      krammerVec_adj_succ_adjPair_right q t hij,
      fun h ↦ krammerVec_mk'_eq_strandSucc_lt q t i (y := strandSucc j) h rfl,
      krammerVec_adj_succ_adjPair_left q t hij,
      fun h ↦ krammerVec_mk'_eq_strand_lt q t i h rfl hs12,
      krammerVec_adj_succ_span q t hij]; module
  · have hKi_xy := krammerVec_mk'_straddle q t i hxy hx0 (hs12.trans hy2)
    have hKj_xy : krammerVec q t j (StrandPair.mk' x y hxy) =
        Pi.single (StrandPair.mk' x y hxy) 1 +
          (t * (q - 1) ^ 2) • Pi.single (StrandPair.mk' (strandSucc i) (strandSucc j) hs12) 1 :=
      h_adj_j_eq ▸ krammerVec_mk'_straddle q t j hxy hxj hy2
    simp only [krammerMatrix_mulVec_single, Matrix.mulVec_add, Matrix.mulVec_smul,
      hKi_xy, hKj_xy, krammerVec_adjPair q t i,
      krammerVec_adj_succ_adjPair_right q t hij,
      fun h ↦ krammerVec_mk'_eq_strandSucc_lt q t i (y := strandSucc j) h rfl,
      krammerVec_adj_succ_adjPair_left q t hij,
      fun h ↦ krammerVec_mk'_eq_strand_lt q t i h rfl hs12,
      krammerVec_adj_succ_span q t hij]; module

private theorem krammerMatrix_braid_of_snd_gt (q t : R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) {x y : Fin n} (hxy : x < y) (hx : strand i ≤ x)
    (hy2 : strandSucc j < y) :
    (krammerMatrix q t i * krammerMatrix q t j * krammerMatrix q t i) *ᵥ
        Pi.single (StrandPair.mk' x y hxy) 1 =
      (krammerMatrix q t j * krammerMatrix q t i * krammerMatrix q t j) *ᵥ
        Pi.single (StrandPair.mk' x y hxy) 1 := by
  have hji_eq : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hs01 : strand i < strandSucc i := strand_lt_strandSucc i
  have hs12 : strandSucc i < strandSucc j := hji_eq ▸ strand_lt_strandSucc j
  have hs0j : strand i < strand j := hji_eq ▸ hs01
  have hy1 : strandSucc i < y := hs12.trans hy2
  have hy0 : strand i < y := hs01.trans hy1
  have h_adj_j_eq : adjPair j = StrandPair.mk' (strandSucc i) (strandSucc j) hs12 :=
    StrandPair.ext hji_eq rfl
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hKi1 : ∀ h, krammerVec q t i (StrandPair.mk' (strand i) y h) =
      Pi.single (StrandPair.mk' (strandSucc i) y hy1) 1 +
        (t * q * (q - 1)) • Pi.single (adjPair i) 1 :=
    fun h ↦ krammerVec_mk'_eq_strand_lt q t i h rfl hy1
  have hKi2 : ∀ h, krammerVec q t i (StrandPair.mk' (strandSucc i) y h) =
      q • Pi.single (StrandPair.mk' (strand i) y hy0) 1 +
        (1 - q) • Pi.single (StrandPair.mk' (strandSucc i) y hy1) 1 :=
    fun h ↦ krammerVec_mk'_eq_strandSucc_lt q t i h rfl
  have hKi3 : ∀ h, krammerVec q t i (StrandPair.mk' (strandSucc j) y h) =
      Pi.single (StrandPair.mk' (strandSucc j) y hy2) 1 :=
    fun h ↦ krammerVec_mk'_disjoint q t i h (Or.inr hs12)
  have hKj1 : ∀ h, krammerVec q t j (StrandPair.mk' (strand i) y h) =
      Pi.single (StrandPair.mk' (strand i) y hy0) 1 +
        (t * (q - 1) ^ 2) • Pi.single (StrandPair.mk' (strandSucc i) (strandSucc j) hs12) 1 :=
    fun h ↦ h_adj_j_eq ▸ krammerVec_mk'_straddle q t j h hs0j hy2
  have hKj2 : ∀ h, krammerVec q t j (StrandPair.mk' (strandSucc i) y h) =
      Pi.single (StrandPair.mk' (strandSucc j) y hy2) 1 +
        (t * q * (q - 1)) • Pi.single (StrandPair.mk' (strandSucc i) (strandSucc j) hs12) 1 :=
    fun h ↦ h_adj_j_eq ▸ krammerVec_mk'_eq_strand_lt q t j h hji_eq.symm hy2
  have hKj3 : ∀ h, krammerVec q t j (StrandPair.mk' (strandSucc j) y h) =
      q • Pi.single (StrandPair.mk' (strandSucc i) y hy1) 1 +
        (1 - q) • Pi.single (StrandPair.mk' (strandSucc j) y hy2) 1 := by
    intro h; have h₁ := krammerVec_mk'_eq_strandSucc_lt q t j h rfl
    have heq : StrandPair.mk' (strand j) y ((strand_lt_strandSucc j).trans h) =
      StrandPair.mk' (strandSucc i) y hy1 := StrandPair.ext hji_eq rfl
    rwa [heq] at h₁
  have hx_cases : x = strand i ∨ x = strandSucc i ∨ x = strandSucc j ∨ strandSucc j < x := by
    simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff, val_strand, val_strandSucc] at hij hx ⊢; omega
  rcases hx_cases with rfl | rfl | rfl | hx2
  · simp only [krammerMatrix_mulVec_single, Matrix.mulVec_add, Matrix.mulVec_smul,
      hKi1, hKi3, hKj1, hKj2, krammerVec_adjPair q t i,
      krammerVec_adj_succ_adjPair_right q t hij,
      fun h ↦ krammerVec_mk'_eq_strandSucc_lt q t i (y := strandSucc j) h rfl,
      krammerVec_adj_succ_adjPair_left q t hij,
      fun h ↦ krammerVec_mk'_eq_strand_lt q t i h rfl hs12,
      krammerVec_adj_succ_span q t hij]; module
  · simp only [krammerMatrix_mulVec_single, Matrix.mulVec_add, Matrix.mulVec_smul,
      hKi1, hKi2, hKi3, hKj1, hKj2, hKj3,
      krammerVec_adj_succ_adjPair_right q t hij,
      fun h ↦ krammerVec_mk'_eq_strandSucc_lt q t i (y := strandSucc j) h rfl,
      krammerVec_adj_succ_span q t hij]; module
  · simp only [krammerMatrix_mulVec_single, Matrix.mulVec_add, Matrix.mulVec_smul,
      hKi2, hKi3, hKj1, hKj2, hKj3]; module
  · simp only [krammerMatrix_mulVec_single,
      krammerVec_mk'_disjoint q t i hxy (Or.inr (hs12.trans hx2)),
      krammerVec_mk'_disjoint q t j hxy (Or.inr hx2)]

/-- Adjacent elementary Lawrence–Krammer–Bigelow matrices satisfy the Artin braid relation over
any commutative ring. -/
theorem krammerMatrix_braid (q t : R) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    krammerMatrix q t i * krammerMatrix q t j * krammerMatrix q t i =
      krammerMatrix q t j * krammerMatrix q t i * krammerMatrix q t j := by
  suffices hfwd : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      krammerMatrix q t i * krammerMatrix q t j * krammerMatrix q t i =
        krammerMatrix q t j * krammerMatrix q t i * krammerMatrix q t j by
    rcases h with hij | hji
    · exact hfwd hij
    · exact (hfwd hji).symm
  intro i j hij
  apply ext_of_mulVec_single_pair
  intro x y hxy
  by_cases hx0 : x < strand i
  · exact krammerMatrix_braid_of_fst_lt q t hij hxy hx0
  have hx_ge : strand i ≤ x := not_lt.mp hx0
  by_cases hy2 : strandSucc j < y
  · exact krammerMatrix_braid_of_snd_gt q t hij hxy hx_ge hy2
  -- Remaining 3 local pairs `{x, y} ⊆ {strand i, strandSucc i, strandSucc j}`:
  have hs12 : strandSucc i < strandSucc j :=
    strand_eq_strandSucc_of_succ hij ▸ strand_lt_strandSucc j
  have hKi_adj_i : ∀ h, krammerVec q t i (StrandPair.mk' (strand i) (strandSucc i) h) =
      (t * q ^ 2) • Pi.single (adjPair i) 1 := fun _ ↦ krammerVec_adjPair q t i
  have hKj_adj_i' : ∀ h, krammerVec q t j (StrandPair.mk' (strand i) (strandSucc i) h) =
      (1 - q) • Pi.single (adjPair i) 1 +
        q • Pi.single (StrandPair.mk' (strand i) (strandSucc j)
          ((strand_lt_strandSucc i).trans hs12)) 1 :=
    fun _ ↦ krammerVec_adj_succ_adjPair_left q t hij
  have hloc : (x = strand i ∧ y = strandSucc i) ∨ (x = strand i ∧ y = strandSucc j) ∨
      (x = strandSucc i ∧ y = strandSucc j) := by
    simp only [Fin.lt_def, Fin.ext_iff, val_strand, val_strandSucc] at hij hxy hx0 hy2 ⊢; omega
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rcases hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [krammerMatrix_mulVec_single, Matrix.mulVec_add, Matrix.mulVec_smul,
      hKi_adj_i, krammerVec_adjPair q t i, krammerVec_adj_succ_adjPair_left q t hij,
      hKj_adj_i', fun h ↦ krammerVec_mk'_eq_strand_lt q t i h rfl hs12,
      krammerVec_adj_succ_adjPair_right q t hij]; module
  · simp only [krammerMatrix_mulVec_single, Matrix.mulVec_add, Matrix.mulVec_smul,
      krammerVec_adjPair q t i, krammerVec_adj_succ_adjPair_right q t hij,
      fun h ↦ krammerVec_mk'_eq_strandSucc_lt q t i (y := strandSucc j) h rfl,
      krammerVec_adj_succ_adjPair_left q t hij,
      fun h ↦ krammerVec_mk'_eq_strand_lt q t i h rfl hs12,
      krammerVec_adj_succ_span q t hij]; module
  · simp only [krammerMatrix_mulVec_single, Matrix.mulVec_add, Matrix.mulVec_smul,
      krammerVec_adjPair q t i, krammerVec_adj_succ_adjPair_right q t hij,
      fun h ↦ krammerVec_mk'_eq_strandSucc_lt q t i (y := strandSucc j) h rfl,
      krammerVec_adj_succ_span q t hij]; module

/-- Universal cubic factorization `(K_i - I)(K_i + q I)(K_i - t q^2 I) = 0` for the elementary
Lawrence–Krammer–Bigelow matrix over an arbitrary commutative ring. -/
theorem krammerMatrix_cubic (q t : R) (i : Fin (n - 1)) :
    (krammerMatrix q t i - 1) * (krammerMatrix q t i + q • 1) *
      (krammerMatrix q t i - (t * q ^ 2) • 1) = 0 := by
  have hcomm : (krammerMatrix q t i - 1) * (krammerMatrix q t i + q • 1) *
        (krammerMatrix q t i - (t * q ^ 2) • 1) =
      (krammerMatrix q t i - (t * q ^ 2) • 1) *
        ((krammerMatrix q t i + q • 1) * (krammerMatrix q t i - 1)) := by
    simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_assoc, smul_add, smul_sub, smul_smul]; module
  rw [hcomm]
  apply ext_of_mulVec_single_pair
  intro j k hjk
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rcases strandPair_rel_cases i hjk with ⟨hj, hk | rfl | rfl | hk⟩ | ⟨rfl, rfl | hk⟩ | rfl | hj
  · simp only [Matrix.sub_mulVec, Matrix.one_mulVec, krammerMatrix_mulVec_single,
      krammerVec_mk'_disjoint q t i hjk (Or.inl hk), sub_self, Matrix.mulVec_zero]
  · have hKi1 : ∀ h, krammerVec q t i (StrandPair.mk' j (strand i) h) =
        (1 - q) • Pi.single (StrandPair.mk' j (strand i) hj) 1 +
          q • Pi.single (StrandPair.mk' j (strandSucc i) (hj.trans (strand_lt_strandSucc i))) 1 :=
      fun h ↦ krammerVec_mk'_lt_eq_strand q t i h rfl
    have hKi2 : ∀ h, krammerVec q t i (StrandPair.mk' j (strandSucc i) h) =
        Pi.single (StrandPair.mk' j (strand i) hj) 1 +
          (t * q * (q - 1)) • Pi.single (adjPair i) 1 :=
      fun h ↦ krammerVec_mk'_lt_eq_strandSucc q t i h hj rfl
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, krammerMatrix_mulVec_single,
      hKi1, hKi2, krammerVec_adjPair]; module
  · have hKi1 : ∀ h, krammerVec q t i (StrandPair.mk' j (strand i) h) =
        (1 - q) • Pi.single (StrandPair.mk' j (strand i) hj) 1 +
          q • Pi.single (StrandPair.mk' j (strandSucc i) (hj.trans (strand_lt_strandSucc i))) 1 :=
      fun h ↦ krammerVec_mk'_lt_eq_strand q t i h rfl
    have hKi2 : ∀ h, krammerVec q t i (StrandPair.mk' j (strandSucc i) h) =
        Pi.single (StrandPair.mk' j (strand i) hj) 1 +
          (t * q * (q - 1)) • Pi.single (adjPair i) 1 :=
      fun h ↦ krammerVec_mk'_lt_eq_strandSucc q t i h hj rfl
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, krammerMatrix_mulVec_single,
      hKi1, hKi2, krammerVec_adjPair]; module
  · simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, krammerMatrix_mulVec_single,
      krammerVec_mk'_straddle q t i hjk hj hk, krammerVec_adjPair]; module
  · rw [show StrandPair.mk' (strand i) (strandSucc i) hjk = adjPair i from (adjPair_def i).symm]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, krammerMatrix_mulVec_single,
      krammerVec_adjPair]; module
  · have hKi1 : ∀ h, krammerVec q t i (StrandPair.mk' (strand i) k h) =
        Pi.single (StrandPair.mk' (strandSucc i) k hk) 1 +
          (t * q * (q - 1)) • Pi.single (adjPair i) 1 :=
      fun h ↦ krammerVec_mk'_eq_strand_lt q t i h rfl hk
    have hKi2 : ∀ h, krammerVec q t i (StrandPair.mk' (strandSucc i) k h) =
        q • Pi.single (StrandPair.mk' (strand i) k ((strand_lt_strandSucc i).trans hk)) 1 +
          (1 - q) • Pi.single (StrandPair.mk' (strandSucc i) k hk) 1 :=
      fun h ↦ krammerVec_mk'_eq_strandSucc_lt q t i h rfl
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, krammerMatrix_mulVec_single,
      hKi1, hKi2, krammerVec_adjPair]; module
  · have hKi1 : ∀ h, krammerVec q t i (StrandPair.mk' (strand i) k h) =
        Pi.single (StrandPair.mk' (strandSucc i) k hjk) 1 +
          (t * q * (q - 1)) • Pi.single (adjPair i) 1 :=
      fun h ↦ krammerVec_mk'_eq_strand_lt q t i h rfl hjk
    have hKi2 : ∀ h, krammerVec q t i (StrandPair.mk' (strandSucc i) k h) =
        q • Pi.single (StrandPair.mk' (strand i) k ((strand_lt_strandSucc i).trans hjk)) 1 +
          (1 - q) • Pi.single (StrandPair.mk' (strandSucc i) k hjk) 1 :=
      fun h ↦ krammerVec_mk'_eq_strandSucc_lt q t i h rfl
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, krammerMatrix_mulVec_single,
      hKi1, hKi2, krammerVec_adjPair]; module
  · simp only [Matrix.sub_mulVec, Matrix.one_mulVec, krammerMatrix_mulVec_single,
      krammerVec_mk'_disjoint q t i hjk (Or.inr hj), sub_self, Matrix.mulVec_zero]

/-- Expanded universal cubic polynomial identity
`K_i^3 - (1 - q + t q^2) K_i^2 + (-q + t q^2 (1 - q)) K_i + t q^3 I = 0`. -/
theorem krammerMatrix_pow_three (q t : R) (i : Fin (n - 1)) :
    krammerMatrix q t i ^ 3 - (1 - q + t * q ^ 2) • krammerMatrix q t i ^ 2 +
      (-q + t * q ^ 2 * (1 - q)) • krammerMatrix q t i + (t * q ^ 3) • 1 = 0 := by
  set K := krammerMatrix q t i
  have hexp : K ^ 3 - (1 - q + t * q ^ 2) • K ^ 2 + (-q + t * q ^ 2 * (1 - q)) • K +
      (t * q ^ 3) • 1 = (K - 1) * (K + q • 1) * (K - (t * q ^ 2) • 1) := by
    simp only [pow_three, sq, sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_assoc, smul_add, smul_sub, smul_smul]; module
  rw [hexp, krammerMatrix_cubic]

/-- Explicit polynomial inverse of `krammerMatrix (q : R) (t : R) i` when `q, t : Rˣ` are units. -/
def krammerInvMatrix (q t : Rˣ) (i : Fin (n - 1)) : Matrix (StrandPair n) (StrandPair n) R :=
  -(((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 3) •
    (krammerMatrix (q : R) (t : R) i ^ 2 -
      (1 - (q : R) + (t : R) * (q : R) ^ 2) • krammerMatrix (q : R) (t : R) i +
      (-(q : R) + (t : R) * (q : R) ^ 2 * (1 - (q : R))) • 1)

/-- Definitional unfolding of `krammerInvMatrix`. -/
theorem krammerInvMatrix_def (q t : Rˣ) (i : Fin (n - 1)) :
    krammerInvMatrix q t i =
      -(((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 3) •
        (krammerMatrix (q : R) (t : R) i ^ 2 -
          (1 - (q : R) + (t : R) * (q : R) ^ 2) • krammerMatrix (q : R) (t : R) i +
          (-(q : R) + (t : R) * (q : R) ^ 2 * (1 - (q : R))) • 1) := (rfl)

private theorem unit_inv_cancel_tq3 (q t : Rˣ) :
    (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 3) * ((t : R) * (q : R) ^ 3) = 1 := by
  calc
    (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 3) * ((t : R) * (q : R) ^ 3) =
        ((t⁻¹ : Rˣ) * (t : R)) * (((q⁻¹ : Rˣ) : R) * (q : R)) ^ 3 := by ring
    _ = 1 := by simp

/-- Right inverse identity `K_i(q, t) * K_i(q, t)⁻¹ = I`. -/
@[simp, grind =]
theorem krammerMatrix_mul_krammerInvMatrix (q t : Rˣ) (i : Fin (n - 1)) :
    krammerMatrix (q : R) (t : R) i * krammerInvMatrix q t i = 1 := by
  set K := krammerMatrix (q : R) (t : R) i
  have hpow := eq_neg_of_add_eq_zero_left (krammerMatrix_pow_three (q : R) (t : R) i)
  have hmul : K * (K ^ 2 - (1 - (q : R) + (t : R) * (q : R) ^ 2) • K +
      (-(q : R) + (t : R) * (q : R) ^ 2 * (1 - (q : R))) • 1) =
      K ^ 3 - (1 - (q : R) + (t : R) * (q : R) ^ 2) • K ^ 2 +
      (-(q : R) + (t : R) * (q : R) ^ 2 * (1 - (q : R))) • K := by
    simp only [pow_three, sq, mul_add, mul_sub, mul_smul_comm, mul_one, mul_assoc]
  rw [krammerInvMatrix_def, neg_smul, mul_neg, mul_smul_comm, hmul, hpow, smul_neg, neg_neg,
    smul_smul, unit_inv_cancel_tq3, one_smul]

/-- Left inverse identity `K_i(q, t)⁻¹ * K_i(q, t) = I`. -/
@[simp, grind =]
theorem krammerInvMatrix_mul_krammerMatrix (q t : Rˣ) (i : Fin (n - 1)) :
    krammerInvMatrix q t i * krammerMatrix (q : R) (t : R) i = 1 := by
  set K := krammerMatrix (q : R) (t : R) i
  have hpow := eq_neg_of_add_eq_zero_left (krammerMatrix_pow_three (q : R) (t : R) i)
  have hmul : (K ^ 2 - (1 - (q : R) + (t : R) * (q : R) ^ 2) • K +
      (-(q : R) + (t : R) * (q : R) ^ 2 * (1 - (q : R))) • 1) * K =
      K ^ 3 - (1 - (q : R) + (t : R) * (q : R) ^ 2) • K ^ 2 +
      (-(q : R) + (t : R) * (q : R) ^ 2 * (1 - (q : R))) • K := by
    simp only [pow_three, sq, add_mul, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
  rw [krammerInvMatrix_def, neg_smul, neg_mul, smul_mul_assoc, hmul, hpow, smul_neg, neg_neg,
    smul_smul, unit_inv_cancel_tq3, one_smul]

/-- Matrix inverse of `krammerMatrix (q : R) (t : R) i` equals `krammerInvMatrix q t i`. -/
@[simp, grind =]
theorem inv_krammerMatrix (q t : Rˣ) (i : Fin (n - 1)) :
    (krammerMatrix (q : R) (t : R) i)⁻¹ = krammerInvMatrix q t i :=
  Matrix.inv_eq_right_inv (krammerMatrix_mul_krammerInvMatrix q t i)

/-- The `i`-th elementary Lawrence–Krammer–Bigelow operator as an element of
`GL (StrandPair n) R` when `q, t : Rˣ` are units. -/
def krammerGL (q t : Rˣ) (i : Fin (n - 1)) : GL (StrandPair n) R where
  val := krammerMatrix (q : R) (t : R) i
  inv := krammerInvMatrix q t i
  val_inv := krammerMatrix_mul_krammerInvMatrix q t i
  inv_val := krammerInvMatrix_mul_krammerMatrix q t i

/-- Underlying matrix of `krammerGL q t i` is `krammerMatrix (q : R) (t : R) i`. -/
@[simp, grind =]
theorem coe_krammerGL (q t : Rˣ) (i : Fin (n - 1)) :
    (krammerGL q t i : Matrix (StrandPair n) (StrandPair n) R) =
      krammerMatrix (q : R) (t : R) i := (rfl)

/-- Underlying matrix of `(krammerGL q t i)⁻¹` is `krammerInvMatrix q t i`. -/
@[grind =]
theorem coe_krammerGL_inv (q t : Rˣ) (i : Fin (n - 1)) :
    ((krammerGL q t i)⁻¹ : GL (StrandPair n) R).val = krammerInvMatrix q t i := (rfl)

/-- Distant `krammerGL` operators commute. -/
theorem krammerGL_mul_comm (q t : Rˣ) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    krammerGL q t i * krammerGL q t j = krammerGL q t j * krammerGL q t i := by
  apply Units.ext
  simpa only [Units.val_mul, coe_krammerGL] using krammerMatrix_mul_comm (q : R) (t : R) h

/-- Adjacent `krammerGL` operators satisfy the Artin braid relation. -/
theorem krammerGL_braid (q t : Rˣ) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    krammerGL q t i * krammerGL q t j * krammerGL q t i =
      krammerGL q t j * krammerGL q t i * krammerGL q t j := by
  apply Units.ext
  simpa only [Units.val_mul, coe_krammerGL] using krammerMatrix_braid (q : R) (t : R) h

/-- The Lawrence–Krammer–Bigelow representation `BraidGroup n →* GL (StrandPair n) R` sending
`sigma i ↦ krammerGL q t i`. -/
def krammerRep (n : ℕ) (q t : Rˣ) : BraidGroup n →* GL (StrandPair n) R :=
  BraidGroup.lift (krammerGL q t) (fun h ↦ krammerGL_mul_comm q t h)
    (fun h ↦ krammerGL_braid q t h)

/-- Definitional unfolding of `krammerRep`. -/
theorem krammerRep_def (n : ℕ) (q t : Rˣ) :
    krammerRep n q t =
      BraidGroup.lift (krammerGL q t) (fun h ↦ krammerGL_mul_comm q t h)
        (fun h ↦ krammerGL_braid q t h) := (rfl)

/-- Action of `krammerRep n q t` on an elementary braid generator `sigma i`. -/
@[simp, grind =]
theorem krammerRep_sigma (q t : Rˣ) (i : Fin (n - 1)) :
    krammerRep n q t (sigma i) = krammerGL q t i := BraidGroup.lift_sigma _ _ _ i

/-- Underlying matrix of `krammerRep n q t (sigma i)` is `krammerMatrix (q : R) (t : R) i`. -/
theorem coe_krammerRep_sigma (q t : Rˣ) (i : Fin (n - 1)) :
    (krammerRep n q t (sigma i) : Matrix (StrandPair n) (StrandPair n) R) =
      krammerMatrix (q : R) (t : R) i := by rw [krammerRep_sigma, coe_krammerGL]

/-- Uniqueness of `krammerRep`: any homomorphism `BraidGroup n →* GL (StrandPair n) R` sending
every `sigma i` to `krammerGL q t i` equals `krammerRep n q t`. -/
theorem eq_krammerRep_of_sigma {q t : Rˣ} {f : BraidGroup n →* GL (StrandPair n) R}
    (hf : ∀ i : Fin (n - 1), f (sigma i) = krammerGL q t i) : f = krammerRep n q t :=
  hom_ext fun i ↦ by rw [hf i, krammerRep_sigma]

/-- The Lawrence–Krammer–Bigelow module representation on `StrandPair n → R`. -/
def krammerModuleRep (n : ℕ) (q t : Rˣ) :
    Representation R (BraidGroup n) (StrandPair n → R) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (StrandPair n → R)).toMonoidHom.comp
      (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp (krammerRep n q t)))

/-- Definitional unfolding of `krammerModuleRep`. -/
theorem krammerModuleRep_def (n : ℕ) (q t : Rˣ) :
    krammerModuleRep n q t =
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
        ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (StrandPair n → R)).toMonoidHom.comp
          (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp (krammerRep n q t))) := (rfl)

/-- Vector evaluation of `krammerModuleRep n q t b` via left matrix-vector multiplication. -/
@[simp, grind =]
theorem krammerModuleRep_apply (n : ℕ) (q t : Rˣ) (b : BraidGroup n) (v : StrandPair n → R) :
    krammerModuleRep n q t b v =
      (krammerRep n q t b : Matrix (StrandPair n) (StrandPair n) R) *ᵥ v := by
  simp [krammerModuleRep]

end BraidAndCubic

end TauCeti.BraidGroup
