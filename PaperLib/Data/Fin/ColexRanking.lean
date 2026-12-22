module

public import PaperLib.Data.Finset.MultiIndex

/-!
# Bounded-Degree Multi-Index Simplices and Colexicographical Ranking

This module develops the combinatorics and colexicographical linear indexing of bounded-degree
multi-index simplices $I_N^d = \{\alpha \in \mathbb{N}_0^d \mid |\alpha| \le N\}$ on
`MultiIndex d`:

1. **Bounded-degree multi-index simplex and rising-product identities**: the finite set
   `MultiIndex.degreeLeFinset` and subtype `MultiIndex.DegreeLeIndex` with distinguished origin
   `MultiIndex.zeroDegreeLe`, the stars-and-bars cardinality formula
   $|I_N^d| = \binom{N + d}{d}$, the canonical equivalence `MultiIndex.degreeLeEquivFinsupp` with
   `{s : Fin d →₀ ℕ // s.degree ≤ N}`, and the $0$-indexed, `Fin d`-indexed, and $1$-indexed
   rising-product factorial and characteristic-zero field quotient identities.
2. **Zero-extension along the final coordinate**: appending $0$ via `MultiIndex.snocZero` and
   `MultiIndex.snocZeroIndex`, injectivity and preservation of total degree and multi-index
   factorials, and the zero-extended predicate `MultiIndex.IsZeroExtended` with nontrivial positive
   and negative witnesses on $\mathbb{N}_0^2$.
3. **Colexicographical multi-index order and simplex ranking bijection**: highest-differing-index
   characterization and Boolean decision procedure `MultiIndex.colexLtBool`, initial-segment
   monotonicity of `MultiIndex.snocZero`, the canonical order isomorphism
   `MultiIndex.colexRankOrderIso` and bijection `MultiIndex.colexRankEquiv` (`MultiIndex.colexRank`
   and `MultiIndex.colexUnrank`) onto `Fin ((N + d).choose d)`, the predecessor-counting formula,
   dimension-stepping rank invariance under `MultiIndex.snocZeroIndex`, and concrete rank witnesses
   on $I_1^2$.

## Main declarations

- `MultiIndex.degreeLeFinset`, `MultiIndex.DegreeLeIndex`, `MultiIndex.zeroDegreeLe`,
  `MultiIndex.card_degreeLeFinset_eq_choose`, `MultiIndex.card_degreeLeIndex`,
  `MultiIndex.degreeLeEquivFinsupp`: bounded-degree multi-index simplex, stars-and-bars
  cardinality $\binom{N + d}{d}$, and equivalence with bounded-degree finitely supported functions.
- `MultiIndex.factorial_mul_choose_add`, `MultiIndex.factorial_mul_choose_add_eq_prod_fin`,
  `MultiIndex.factorial_mul_choose_add_eq_prod_Icc`, `MultiIndex.cast_choose_add_eq_div_prod`,
  `MultiIndex.cast_choose_add_eq_div_prod_fin`, `MultiIndex.cast_choose_add_eq_div_prod_Icc`:
  rising-product factorial identities in $\mathbb{N}$ and quotient formulas over characteristic-zero
  fields.
- `MultiIndex.snocZero`, `MultiIndex.snocZeroIndex`, `MultiIndex.IsZeroExtended`: zero-extension of
  multi-indices along `Fin.snoc · 0`, bounded-degree restriction, and zero-extended predicate.
- `MultiIndex.toColex_lt_toColex_iff`, `MultiIndex.colexLtBool`,
  `MultiIndex.lt_toColex_snocZero_iff`,
  `MultiIndex.colexSimplexFinset`, `MultiIndex.degreeLeEquivColexSubtype`: colexicographical strict
  order characterization, computable decision test, and zero-extension initial-segment laws.
- `MultiIndex.colexRankOrderIso`, `MultiIndex.colexRankEquiv`, `MultiIndex.colexRank`,
  `MultiIndex.colexUnrank`, `MultiIndex.val_colexRank_eq_card_filter`,
  `MultiIndex.val_colexRank_snocZeroIndex`, `MultiIndex.val_colexRank_lt_choose_iff_last_eq_zero`,
  `MultiIndex.colexUnrank_eq_snocZeroIndex_of_lt`: canonical colexicographical simplex ranking and
  unranking maps, predecessor-counting formula, and dimension-stepping rank invariance.

## References

* Ryeongkyung Yoon, Harish S. Bhat, Braxton Osting, *A non-autonomous equation discovery method
  for time signal classification*, arXiv:2011.11096 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace MultiIndex

section BoundedDegreeSimplex

/-- The bounded-degree multi-index simplex
$I_N^d := \{\alpha \in \mathbb{N}_0^d \mid |\alpha| \le N\}$, constructed by filtering the
coordinatewise order interval `[0, N]^d` (`MultiIndex.iicFinset`). -/
def degreeLeFinset (d N : ℕ) : Finset (MultiIndex d) :=
  (iicFinset fun _ : Fin d ↦ N).filter fun α ↦ α.degree ≤ N

/-- Defining filter formula for `MultiIndex.degreeLeFinset`. -/
theorem degreeLeFinset_def (d N : ℕ) :
    degreeLeFinset d N = (iicFinset fun _ : Fin d ↦ N).filter fun α ↦ α.degree ≤ N := rfl

/-- A multi-index $\alpha \in \mathbb{N}_0^d$ belongs to `MultiIndex.degreeLeFinset d N` if and only
if its total degree satisfies $|\alpha| \le N$. -/
@[simp, grind =]
theorem mem_degreeLeFinset_iff {d N : ℕ} {α : MultiIndex d} :
    α ∈ degreeLeFinset d N ↔ α.degree ≤ N := by
  rw [degreeLeFinset_def, mem_filter, mem_iicFinset_iff, le_iff]
  exact ⟨And.right, fun h ↦ ⟨fun i ↦ (apply_le_degree α i).trans h, h⟩⟩

/-- The zero multi-index $0 \in \mathbb{N}_0^d$ belongs to `MultiIndex.degreeLeFinset d N` for all
$d, N \in \mathbb{N}$. -/
theorem zero_mem_degreeLeFinset (d N : ℕ) :
    (0 : MultiIndex d) ∈ degreeLeFinset d N := by
  simp

/-- Any single-coordinate multi-index `Pi.single i m` with $m \le N$ belongs to
`MultiIndex.degreeLeFinset d N`. -/
theorem single_mem_degreeLeFinset {d N m : ℕ} (i : Fin d) (hm : m ≤ N) :
    Pi.single i m ∈ degreeLeFinset d N :=
  mem_degreeLeFinset_iff.mpr ((degree_single i m).trans_le hm)

/-- The subtype of $d$-dimensional multi-indices of total degree at most $N$,
$\{\alpha \in \mathbb{N}_0^d \mid \alpha \in I_N^d\}$. -/
abbrev DegreeLeIndex (d N : ℕ) : Type :=
  {α : MultiIndex d // α ∈ degreeLeFinset d N}

/-- The zero multi-index packaged as an element of `MultiIndex.DegreeLeIndex d N`. -/
def zeroDegreeLe (d N : ℕ) : DegreeLeIndex d N :=
  ⟨0, zero_mem_degreeLeFinset d N⟩

/-- Defining formula for `MultiIndex.zeroDegreeLe`. -/
theorem zeroDegreeLe_def (d N : ℕ) : zeroDegreeLe d N = ⟨0, zero_mem_degreeLeFinset d N⟩ := rfl

/-- Underlying multi-index of `MultiIndex.zeroDegreeLe`. -/
@[simp, grind =]
theorem coe_zeroDegreeLe (d N : ℕ) : (zeroDegreeLe d N : MultiIndex d) = 0 := rfl

/-- Every bounded-degree multi-index subtype `MultiIndex.DegreeLeIndex d N` is nonempty, witnessed
by `MultiIndex.zeroDegreeLe d N`. -/
theorem nonempty_degreeLeIndex (d N : ℕ) :
    Nonempty (DegreeLeIndex d N) :=
  ⟨zeroDegreeLe d N⟩

/-- Stars-and-bars cardinality formula: the finite set `MultiIndex.degreeLeFinset d N` of
$d$-dimensional multi-indices of total degree at most $N$ has cardinality $\binom{N + d}{d}$. -/
@[simp, grind =]
theorem card_degreeLeFinset_eq_choose (d N : ℕ) :
    (degreeLeFinset d N).card = Nat.choose (N + d) d := by
  induction d generalizing N with
  | zero =>
    have heq : degreeLeFinset 0 N = {(0 : MultiIndex 0)} := by
      ext α
      rw [Subsingleton.elim α 0, mem_singleton]
      exact iff_of_true (zero_mem_degreeLeFinset 0 N) rfl
    rw [heq]
    simp
  | succ d ih_d =>
    induction N with
    | zero =>
      have heq : degreeLeFinset (d + 1) 0 = {(0 : MultiIndex (d + 1))} := by
        ext α
        simp
      rw [heq]
      simp
    | succ N ih_N =>
      let S := degreeLeFinset (d + 1) (N + 1)
      let snoc0 : MultiIndex d → MultiIndex (d + 1) := fun β ↦ Fin.snoc β 0
      have hsplit := card_filter_add_card_filter_not (s := S)
        (fun α : MultiIndex (d + 1) ↦ α (Fin.last d) = 0)
      have h0 : (S.filter fun α : MultiIndex (d + 1) ↦ α (Fin.last d) = 0) =
          image snoc0 (degreeLeFinset d (N + 1)) := by
        ext α
        simp only [S, snoc0, mem_filter, mem_degreeLeFinset_iff, mem_image]
        refine ⟨fun ⟨hdeg, hlast⟩ ↦ ⟨Fin.init α, ?_, ?_⟩, ?_⟩
        · rw [degree_def, Fin.sum_univ_castSucc, hlast, add_zero] at hdeg
          exact hdeg
        · ext k
          cases k using Fin.lastCases with
          | last => simpa using hlast.symm
          | cast k => simp [Fin.init]
        · rintro ⟨β, hβ, rfl⟩
          refine ⟨?_, by simp⟩
          rw [degree_def, Fin.sum_univ_castSucc]
          simpa [degree_def] using hβ
      have h1 : (S.filter fun α : MultiIndex (d + 1) ↦ ¬ α (Fin.last d) = 0) =
          image (fun β : MultiIndex (d + 1) ↦ β + Pi.single (Fin.last d) 1)
            (degreeLeFinset (d + 1) N) := by
        ext α
        simp only [S, mem_filter, mem_degreeLeFinset_iff, mem_image]
        refine ⟨fun ⟨hdeg, hlast⟩ ↦ ?_, ?_⟩
        · have hle : (Pi.single (Fin.last d) 1 : MultiIndex (d + 1)) ≤ α := fun k ↦ by
            rcases eq_or_ne k (Fin.last d) with rfl | hk
            · simp only [Pi.single_eq_same]
              omega
            · simp [hk]
          refine ⟨α - Pi.single (Fin.last d) 1, ?_, sub_add_cancel hle⟩
          rw [degree_sub hle, degree_single]
          omega
        · rintro ⟨β, hβ, rfl⟩
          rw [degree_add, degree_single]
          exact ⟨by omega, by simp⟩
      have hinj0 : Function.Injective snoc0 :=
        fun a b h ↦ funext fun k ↦ by simpa [snoc0] using congr_fun h k.castSucc
      rw [h0, h1, card_image_of_injective _ hinj0,
        card_image_of_injective _ (add_left_injective _), ih_d (N + 1), ih_N] at hsplit
      dsimp only [S] at hsplit
      have h1_eq : N + 1 + (d + 1) = (N + d + 1) + 1 := by omega
      have h2_eq : N + 1 + d = N + d + 1 := by omega
      have h3_eq : N + (d + 1) = N + d + 1 := by omega
      rw [h1_eq, Nat.choose_succ_succ (N + d + 1) d]
      rw [h2_eq, h3_eq] at hsplit
      rw [← hsplit, add_comm]

/-- The cardinality of the bounded-degree multi-index subtype `MultiIndex.DegreeLeIndex d N` equals
$\binom{N + d}{d}$. -/
theorem card_degreeLeIndex (d N : ℕ) :
    Fintype.card (DegreeLeIndex d N) = Nat.choose (N + d) d := by
  rw [Fintype.card_coe, card_degreeLeFinset_eq_choose]

/-- Under `MultiIndex.equivFinsupp`, `Finsupp.degree` agrees with `MultiIndex.degree`. -/
@[simp, grind =]
theorem degree_equivFinsupp {d : ℕ} (α : MultiIndex d) :
    (equivFinsupp α).degree = α.degree := by
  rw [Finsupp.degree_eq_sum, degree_def]
  simp only [equivFinsupp_apply]

/-- Membership of $\alpha \in \mathbb{N}_0^d$ in `MultiIndex.degreeLeFinset d N` is equivalent to
`(MultiIndex.equivFinsupp α).degree ≤ N`. -/
theorem mem_degreeLeFinset_iff_degree_equivFinsupp_le {d N : ℕ} (α : MultiIndex d) :
    α ∈ degreeLeFinset d N ↔ (equivFinsupp α).degree ≤ N := by
  rw [mem_degreeLeFinset_iff, degree_equivFinsupp]

/-- Canonical equivalence between `MultiIndex.DegreeLeIndex d N` and the subtype
`{s : Fin d →₀ ℕ // s.degree ≤ N}` of finitely supported multi-indices of `Finsupp.degree` at most
$N$. -/
noncomputable def degreeLeEquivFinsupp (d N : ℕ) :
    DegreeLeIndex d N ≃ {s : Fin d →₀ ℕ // s.degree ≤ N} :=
  equivFinsupp.subtypeEquiv mem_degreeLeFinset_iff_degree_equivFinsupp_le

/-- Defining subtype-equivalence formula for `MultiIndex.degreeLeEquivFinsupp`. -/
theorem degreeLeEquivFinsupp_def (d N : ℕ) :
    degreeLeEquivFinsupp d N =
      equivFinsupp.subtypeEquiv mem_degreeLeFinset_iff_degree_equivFinsupp_le := rfl

/-- Forward underlying `Finsupp` evaluation of `MultiIndex.degreeLeEquivFinsupp`. -/
@[simp, grind =]
theorem coe_degreeLeEquivFinsupp_apply (d N : ℕ) (α : DegreeLeIndex d N) :
    (degreeLeEquivFinsupp d N α : Fin d →₀ ℕ) = equivFinsupp α.val := rfl

/-- Inverse underlying `MultiIndex` evaluation of `MultiIndex.degreeLeEquivFinsupp`. -/
@[simp, grind =]
theorem coe_degreeLeEquivFinsupp_symm_apply (d N : ℕ)
    (s : {s : Fin d →₀ ℕ // s.degree ≤ N}) :
    ((degreeLeEquivFinsupp d N).symm s : MultiIndex d) = equivFinsupp.symm s.val := rfl

private lemma prod_range_add_succ_eq_prod_Icc {M : Type*} [CommMonoid M] (d : ℕ) (f : ℕ → M) :
    ∏ k ∈ range d, f (k + 1) = ∏ k ∈ Icc 1 d, f k := by
  induction d with
  | zero => simp
  | succ d ih => rw [prod_range_succ, prod_Icc_succ_top (by omega), ih]

/-- $0$-indexed rising-product factorial identity: for all $d, N \in \mathbb{N}$,
$d! \binom{N + d}{d} = \prod_{k=0}^{d-1} (N + (k + 1))$. -/
theorem factorial_mul_choose_add (d N : ℕ) :
    d.factorial * Nat.choose (N + d) d = ∏ k ∈ range d, (N + (k + 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hchoose : (N + (d + 1)) * Nat.choose (N + d) d =
        (d + 1) * Nat.choose (N + (d + 1)) (d + 1) := by
      have h := Nat.add_one_mul_choose_eq (N + d) d
      have h1 : N + d + 1 = N + (d + 1) := by omega
      rw [h1] at h
      linarith
    calc
      (d + 1).factorial * Nat.choose (N + (d + 1)) (d + 1) =
          d.factorial * ((d + 1) * Nat.choose (N + (d + 1)) (d + 1)) := by
            rw [Nat.factorial_succ]
            ring
      _ = d.factorial * ((N + (d + 1)) * Nat.choose (N + d) d) := by rw [← hchoose]
      _ = (d.factorial * Nat.choose (N + d) d) * (N + (d + 1)) := by ring
      _ = (∏ k ∈ range d, (N + (k + 1))) * (N + (d + 1)) := by rw [ih]
      _ = ∏ k ∈ range (d + 1), (N + (k + 1)) := (prod_range_succ _ d).symm

/-- `Fin d`-indexed rising-product factorial identity: for all $d, N \in \mathbb{N}$,
$d! \binom{N + d}{d} = \prod_{k : \mathrm{Fin}\, d} (N + (k + 1))$. -/
theorem factorial_mul_choose_add_eq_prod_fin (d N : ℕ) :
    d.factorial * Nat.choose (N + d) d = ∏ k : Fin d, (N + (k.val + 1)) :=
  (factorial_mul_choose_add d N).trans (Fin.prod_univ_eq_prod_range (fun k ↦ N + (k + 1)) d).symm

/-- $1$-indexed rising-product factorial identity: for all $d, N \in \mathbb{N}$,
$d! \binom{N + d}{d} = \prod_{k=1}^d (N + k)$. -/
theorem factorial_mul_choose_add_eq_prod_Icc (d N : ℕ) :
    d.factorial * Nat.choose (N + d) d = ∏ k ∈ Icc 1 d, (N + k) :=
  (factorial_mul_choose_add d N).trans (prod_range_add_succ_eq_prod_Icc d fun k ↦ N + k)

/-- $0$-indexed rising-product identity for $|I_N^d|$:
$d! |I_N^d| = \prod_{k=0}^{d-1} (N + (k + 1))$. -/
theorem factorial_mul_card_degreeLeFinset (d N : ℕ) :
    d.factorial * (degreeLeFinset d N).card = ∏ k ∈ range d, (N + (k + 1)) := by
  rw [card_degreeLeFinset_eq_choose, factorial_mul_choose_add]

/-- `Fin d`-indexed rising-product identity for $|I_N^d|$:
$d! |I_N^d| = \prod_{k : \mathrm{Fin}\, d} (N + (k + 1))$. -/
theorem factorial_mul_card_degreeLeFinset_eq_prod_fin (d N : ℕ) :
    d.factorial * (degreeLeFinset d N).card = ∏ k : Fin d, (N + (k.val + 1)) := by
  rw [card_degreeLeFinset_eq_choose, factorial_mul_choose_add_eq_prod_fin]

/-- $1$-indexed rising-product identity for $|I_N^d|$:
$d! |I_N^d| = \prod_{k=1}^d (N + k)$. -/
theorem factorial_mul_card_degreeLeFinset_eq_prod_Icc (d N : ℕ) :
    d.factorial * (degreeLeFinset d N).card = ∏ k ∈ Icc 1 d, (N + k) := by
  rw [card_degreeLeFinset_eq_choose, factorial_mul_choose_add_eq_prod_Icc]

/-- Over any field $K$ of characteristic zero, $\binom{N + d}{d}$ equals
$(d!)^{-1} \prod_{k=0}^{d-1} (N + (k + 1))$. -/
theorem cast_choose_add_eq_div_prod {K : Type*} [Field K] [CharZero K] (d N : ℕ) :
    (Nat.choose (N + d) d : K) =
      (∏ k ∈ range d, ((N : K) + ((k : K) + 1))) / (d.factorial : K) := by
  have hfac : (d.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [eq_div_iff hfac, mul_comm]
  exact_mod_cast factorial_mul_choose_add d N

/-- Over any field $K$ of characteristic zero, $\binom{N + d}{d}$ equals
$(d!)^{-1} \prod_{k : \mathrm{Fin}\, d} (N + (k + 1))$. -/
theorem cast_choose_add_eq_div_prod_fin {K : Type*} [Field K] [CharZero K] (d N : ℕ) :
    (Nat.choose (N + d) d : K) =
      (∏ k : Fin d, ((N : K) + ((k.val : K) + 1))) / (d.factorial : K) := by
  rw [cast_choose_add_eq_div_prod,
    Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (N : K) + ((k : K) + 1)) d]

/-- Over any field $K$ of characteristic zero, $\binom{N + d}{d}$ equals
$(d!)^{-1} \prod_{k=1}^d (N + k)$. -/
theorem cast_choose_add_eq_div_prod_Icc {K : Type*} [Field K] [CharZero K] (d N : ℕ) :
    (Nat.choose (N + d) d : K) =
      (∏ k ∈ Icc 1 d, ((N : K) + (k : K))) / (d.factorial : K) := by
  rw [cast_choose_add_eq_div_prod]
  congr 1
  simpa only [Nat.cast_add, Nat.cast_one] using
    prod_range_add_succ_eq_prod_Icc d (fun k : ℕ ↦ (N : K) + (k : K))

/-- Over any field $K$ of characteristic zero, the cardinality $|I_N^d|$ satisfies
$|I_N^d| = (d!)^{-1} \prod_{k=0}^{d-1} (N + (k + 1))$ in $K$. -/
theorem cast_card_degreeLeFinset_eq_div_prod {K : Type*} [Field K] [CharZero K] (d N : ℕ) :
    ((degreeLeFinset d N).card : K) =
      (∏ k ∈ range d, ((N : K) + ((k : K) + 1))) / (d.factorial : K) := by
  rw [card_degreeLeFinset_eq_choose, cast_choose_add_eq_div_prod]

/-- Over any field $K$ of characteristic zero, the cardinality $|I_N^d|$ satisfies
$|I_N^d| = (d!)^{-1} \prod_{k=1}^d (N + k)$ in $K$. -/
theorem cast_card_degreeLeFinset_eq_div_prod_Icc {K : Type*} [Field K] [CharZero K] (d N : ℕ) :
    ((degreeLeFinset d N).card : K) =
      (∏ k ∈ Icc 1 d, ((N : K) + (k : K))) / (d.factorial : K) := by
  rw [card_degreeLeFinset_eq_choose, cast_choose_add_eq_div_prod_Icc]

end BoundedDegreeSimplex

section ZeroExtension

variable {d : ℕ}

/-- Zero-extension of a $d$-dimensional multi-index $\ell \in \mathbb{N}_0^d$ to
$\mathbb{N}_0^{d+1}$ by appending $0$ in the final coordinate (`Fin.snoc ℓ 0`). -/
def snocZero (ℓ : MultiIndex d) : MultiIndex (d + 1) :=
  Fin.snoc ℓ 0

/-- Defining formula for `MultiIndex.snocZero`. -/
theorem snocZero_def (ℓ : MultiIndex d) : snocZero ℓ = Fin.snoc ℓ 0 := rfl

/-- Evaluating `MultiIndex.snocZero ℓ` at `k.castSucc` recovers $\ell_k$. -/
@[simp, grind =]
theorem snocZero_apply_castSucc (ℓ : MultiIndex d) (k : Fin d) :
    snocZero ℓ k.castSucc = ℓ k := by
  simp [snocZero]

/-- Evaluating `MultiIndex.snocZero ℓ` at `Fin.last d` yields $0$. -/
@[simp, grind =]
theorem snocZero_apply_last (ℓ : MultiIndex d) :
    snocZero ℓ (Fin.last d) = 0 := by
  simp [snocZero]

/-- Zero-extending the zero multi-index yields the zero multi-index. -/
@[simp, grind =]
theorem snocZero_zero :
    snocZero (0 : MultiIndex d) = 0 := by
  ext k
  cases k using Fin.lastCases <;> simp

/-- Zero-extension `MultiIndex.snocZero` is injective. -/
theorem snocZero_injective :
    Function.Injective (snocZero (d := d)) := by
  intro ℓ m h
  ext k
  simpa only [snocZero_apply_castSucc] using congr_fun h k.castSucc

/-- Injectivity characterization for `MultiIndex.snocZero`. -/
@[simp, grind =]
theorem snocZero_inj {ℓ m : MultiIndex d} :
    snocZero ℓ = snocZero m ↔ ℓ = m :=
  snocZero_injective.eq_iff

/-- Zero-extension preserves total degree `MultiIndex.degree`. -/
@[simp, grind =]
theorem degree_snocZero (ℓ : MultiIndex d) :
    (snocZero ℓ).degree = ℓ.degree := by
  rw [degree_def, Fin.sum_univ_castSucc, snocZero_apply_last, add_zero, degree_def]
  simp only [snocZero_apply_castSucc]

/-- Zero-extension preserves multi-index factorials `MultiIndex.factorial`. -/
@[simp, grind =]
theorem factorial_snocZero (ℓ : MultiIndex d) :
    (snocZero ℓ).factorial = ℓ.factorial := by
  rw [factorial_def, Fin.prod_univ_castSucc, snocZero_apply_last, Nat.factorial_zero, mul_one,
    factorial_def]
  simp only [snocZero_apply_castSucc]

/-- A zero-extended multi-index belongs to $I_N^{d+1}$ if and only if the original multi-index
belongs to $I_N^d$. -/
@[grind =]
theorem snocZero_mem_degreeLeFinset_iff {N : ℕ} {ℓ : MultiIndex d} :
    snocZero ℓ ∈ degreeLeFinset (d + 1) N ↔ ℓ ∈ degreeLeFinset d N := by
  simp

/-- Zero-extension on bounded-degree multi-indices `MultiIndex.DegreeLeIndex`, mapping
$\ell \in I_N^d$ to `MultiIndex.snocZero ℓ` in $I_N^{d+1}$. -/
def snocZeroIndex {N : ℕ} (ℓ : DegreeLeIndex d N) : DegreeLeIndex (d + 1) N :=
  ⟨snocZero ℓ.val, snocZero_mem_degreeLeFinset_iff.mpr ℓ.property⟩

/-- Defining formula for `MultiIndex.snocZeroIndex`. -/
theorem snocZeroIndex_def {N : ℕ} (ℓ : DegreeLeIndex d N) :
    snocZeroIndex ℓ = ⟨snocZero ℓ.val, snocZero_mem_degreeLeFinset_iff.mpr ℓ.property⟩ := rfl

/-- Underlying multi-index of `MultiIndex.snocZeroIndex`. -/
@[simp, grind =]
theorem coe_snocZeroIndex {N : ℕ} (ℓ : DegreeLeIndex d N) :
    (snocZeroIndex ℓ : MultiIndex (d + 1)) = snocZero ℓ.val := rfl

/-- Zero-extension maps `MultiIndex.zeroDegreeLe d N` to `MultiIndex.zeroDegreeLe (d + 1) N`. -/
@[simp, grind =]
theorem snocZeroIndex_zeroDegreeLe (d N : ℕ) :
    snocZeroIndex (zeroDegreeLe d N) = zeroDegreeLe (d + 1) N := by
  apply Subtype.ext
  simp

/-- Bounded-degree zero-extension `MultiIndex.snocZeroIndex` is injective. -/
theorem snocZeroIndex_injective {N : ℕ} :
    Function.Injective (snocZeroIndex (d := d) (N := N)) := by
  intro ℓ m h
  exact Subtype.ext (snocZero_injective (congrArg Subtype.val h))

/-- Injectivity characterization for `MultiIndex.snocZeroIndex`. -/
@[simp, grind =]
theorem snocZeroIndex_inj {N : ℕ} {ℓ m : DegreeLeIndex d N} :
    snocZeroIndex ℓ = snocZeroIndex m ↔ ℓ = m :=
  snocZeroIndex_injective.eq_iff

/-- A multi-index $\alpha \in \mathbb{N}_0^{d+1}$ is zero-extended when its final coordinate
$\alpha_d$ vanishes. -/
def IsZeroExtended (α : MultiIndex (d + 1)) : Prop :=
  α (Fin.last d) = 0

/-- Defining characterization of `MultiIndex.IsZeroExtended`. -/
@[simp, grind =]
theorem isZeroExtended_iff (α : MultiIndex (d + 1)) :
    IsZeroExtended α ↔ α (Fin.last d) = 0 := Iff.rfl

private lemma snocZero_init_of_last_eq_zero {α : MultiIndex (d + 1)}
    (hlast : α (Fin.last d) = 0) :
    snocZero (Fin.init α) = α := by
  ext k
  cases k using Fin.lastCases with
  | last => simpa only [snocZero_apply_last] using hlast.symm
  | cast k => simp [Fin.init]

/-- A multi-index $\alpha \in \mathbb{N}_0^{d+1}$ satisfies `MultiIndex.IsZeroExtended` if and only
if it lies in the range of `MultiIndex.snocZero`. -/
theorem isZeroExtended_iff_exists_snocZero (α : MultiIndex (d + 1)) :
    IsZeroExtended α ↔ ∃ ℓ : MultiIndex d, snocZero ℓ = α := by
  rw [isZeroExtended_iff]
  refine ⟨fun h ↦ ⟨Fin.init α, snocZero_init_of_last_eq_zero h⟩, ?_⟩
  rintro ⟨ℓ, rfl⟩
  exact snocZero_apply_last ℓ

/-- Positive non-vacuity witness for `MultiIndex.IsZeroExtended` on the nontrivial carrier
$\mathbb{N}_0^2$: the nonzero multi-index $(1, 0)$ is zero-extended. -/
theorem exists_isZeroExtended :
    ∃ α : MultiIndex 2, α ≠ 0 ∧ IsZeroExtended α := by
  refine ⟨snocZero (fun _ : Fin 1 ↦ 1), ?_, ?_⟩
  · intro h
    have h0 : snocZero (fun _ : Fin 1 ↦ 1) (0 : Fin 1).castSucc = 0 := congr_fun h _
    rw [snocZero_apply_castSucc] at h0
    exact one_ne_zero h0
  · rw [isZeroExtended_iff, snocZero_apply_last]

/-- Negative non-tautology witness for `MultiIndex.IsZeroExtended` on the nontrivial carrier
$\mathbb{N}_0^2$: the multi-index $(0, 1)$ is not zero-extended. -/
theorem exists_not_isZeroExtended :
    ∃ α : MultiIndex 2, ¬ IsZeroExtended α :=
  ⟨Pi.single (Fin.last 1) 1, by simp⟩

end ZeroExtension

section ColexOrder

variable {d : ℕ}

/-- Highest-differing-coordinate characterization of the colexicographical strict linear order on
$\mathbb{N}_0^d$: $\ell <_{\mathrm{colex}} m$ if and only if there exists $k \in \mathrm{Fin}\, d$
such that $\ell_j = m_j$ for all $j > k$ and $\ell_k < m_k$. -/
theorem toColex_lt_toColex_iff {ℓ m : MultiIndex d} :
    toColex ℓ < toColex m ↔ ∃ k : Fin d, (∀ j : Fin d, k < j → ℓ j = m j) ∧ ℓ k < m k := Iff.rfl

/-- Computable Boolean decision test for the colexicographical strict order on $\mathbb{N}_0^d$. -/
def colexLtBool (ℓ m : MultiIndex d) : Bool :=
  (List.finRange d).any fun k ↦
    ((List.finRange d).all fun j ↦ if k < j then decide (ℓ j = m j) else true) &&
      decide (ℓ k < m k)

/-- Defining formula for `MultiIndex.colexLtBool`. -/
theorem colexLtBool_def (ℓ m : MultiIndex d) :
    colexLtBool ℓ m = (List.finRange d).any fun k ↦
      ((List.finRange d).all fun j ↦ if k < j then decide (ℓ j = m j) else true) &&
        decide (ℓ k < m k) := rfl

/-- `MultiIndex.colexLtBool` evaluates to `true` if and only if `toColex ℓ < toColex m`. -/
@[simp, grind =]
theorem colexLtBool_eq_true_iff {ℓ m : MultiIndex d} :
    colexLtBool ℓ m = true ↔ toColex ℓ < toColex m := by
  rw [colexLtBool_def, toColex_lt_toColex_iff]
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq]
  refine exists_congr fun k ↦ and_congr ?_ Iff.rfl
  constructor
  · intro h j hj
    simpa [hj] using h j
  · intro h j
    by_cases hj : k < j
    · simp [hj, h j hj]
    · simp [hj]

/-- Zero is the minimum of $\mathbb{N}_0^d$ in the colexicographical order. -/
theorem toColex_zero_le (ℓ : MultiIndex d) :
    toColex (0 : MultiIndex d) ≤ toColex ℓ :=
  Pi.toColex_monotone fun _ ↦ Nat.zero_le _

/-- Zero-extension `MultiIndex.snocZero` is strictly order-preserving for the colexicographical
order on multi-indices. -/
theorem toColex_snocZero_strictMono :
    StrictMono (fun ℓ : Colex (MultiIndex d) ↦ toColex (snocZero (ofColex ℓ))) := by
  intro a b hab
  rcases toColex_lt_toColex_iff.mp hab with ⟨k, hgt, hlt⟩
  refine toColex_lt_toColex_iff.mpr
    ⟨k.castSucc, ?_, by simpa only [snocZero_apply_castSucc, Pi.ofColex_apply] using hlt⟩
  intro j hj
  cases j using Fin.lastCases with
  | last => simp only [snocZero_apply_last]
  | cast j =>
    have hkj : k < j := Fin.castSucc_lt_castSucc_iff.mp hj
    simpa only [snocZero_apply_castSucc, Pi.ofColex_apply] using hgt j hkj

/-- Strict colexicographical monotonicity of `MultiIndex.snocZero`. -/
@[simp, grind =]
theorem toColex_snocZero_lt_iff {ℓ m : MultiIndex d} :
    toColex (snocZero ℓ) < toColex (snocZero m) ↔ toColex ℓ < toColex m :=
  toColex_snocZero_strictMono.lt_iff_lt (a := toColex ℓ) (b := toColex m)

/-- Weak colexicographical monotonicity of `MultiIndex.snocZero`. -/
@[simp, grind =]
theorem toColex_snocZero_le_iff {ℓ m : MultiIndex d} :
    toColex (snocZero ℓ) ≤ toColex (snocZero m) ↔ toColex ℓ ≤ toColex m :=
  toColex_snocZero_strictMono.le_iff_le (a := toColex ℓ) (b := toColex m)

/-- Initial-segment property of zero-extension in colexicographical order: any multi-index
$\alpha \in \mathbb{N}_0^{d+1}$ strictly preceding `MultiIndex.snocZero ℓ` has $\alpha_d = 0$ and
satisfies `toColex (Fin.init α) < toColex ℓ`. -/
theorem lt_toColex_snocZero_iff {α : MultiIndex (d + 1)} {ℓ : MultiIndex d} :
    toColex α < toColex (snocZero ℓ) ↔
      α (Fin.last d) = 0 ∧ toColex (Fin.init α) < toColex ℓ := by
  constructor
  · intro h
    rcases toColex_lt_toColex_iff.mp h with ⟨k, hgt, hlt⟩
    cases k using Fin.lastCases with
    | last =>
      simp only [snocZero_apply_last, not_lt_zero] at hlt
    | cast k =>
      have hlast : α (Fin.last d) = 0 := by
        simpa only [snocZero_apply_last] using hgt (Fin.last d) (Fin.castSucc_lt_last k)
      refine ⟨hlast, toColex_lt_toColex_iff.mpr
        ⟨k, ?_, by simpa only [Fin.init, snocZero_apply_castSucc] using hlt⟩⟩
      intro j hj
      simpa only [Fin.init, snocZero_apply_castSucc] using
        hgt j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
  · rintro ⟨hlast, hinit⟩
    rw [← snocZero_init_of_last_eq_zero hlast, toColex_snocZero_lt_iff]
    exact hinit

/-- Every zero-extended multi-index strictly precedes every multi-index with positive final
coordinate in the colexicographical order. -/
theorem toColex_snocZero_lt_of_last_pos {ℓ : MultiIndex d} {α : MultiIndex (d + 1)}
    (hpos : 0 < α (Fin.last d)) :
    toColex (snocZero ℓ) < toColex α := by
  refine toColex_lt_toColex_iff.mpr
    ⟨Fin.last d, ?_, by simpa only [snocZero_apply_last] using hpos⟩
  intro j hj
  exact absurd hj (not_lt_of_ge (Fin.le_last j))

/-- The finite set $I_N^d$ embedded into `Colex (MultiIndex d)` for colexicographical sorting. -/
def colexSimplexFinset (d N : ℕ) : Finset (Colex (MultiIndex d)) :=
  (degreeLeFinset d N).map toColex.toEmbedding

/-- Defining formula for `MultiIndex.colexSimplexFinset`. -/
theorem colexSimplexFinset_def (d N : ℕ) :
    colexSimplexFinset d N = (degreeLeFinset d N).map toColex.toEmbedding := rfl

/-- Membership in `MultiIndex.colexSimplexFinset d N` corresponds to membership of `ofColex x` in
`MultiIndex.degreeLeFinset d N`. -/
@[simp, grind =]
theorem mem_colexSimplexFinset_iff {d N : ℕ} {x : Colex (MultiIndex d)} :
    x ∈ colexSimplexFinset d N ↔ ofColex x ∈ degreeLeFinset d N := by
  simp [colexSimplexFinset]

/-- The cardinality of `MultiIndex.colexSimplexFinset d N` equals $\binom{N + d}{d}$. -/
@[simp, grind =]
theorem card_colexSimplexFinset (d N : ℕ) :
    (colexSimplexFinset d N).card = Nat.choose (N + d) d := by
  simp [colexSimplexFinset]

/-- Canonical equivalence between `MultiIndex.DegreeLeIndex d N` and the colexicographically ordered
subtype `{x : Colex (MultiIndex d) // x ∈ colexSimplexFinset d N}`. -/
def degreeLeEquivColexSubtype (d N : ℕ) :
    DegreeLeIndex d N ≃ {x : Colex (MultiIndex d) // x ∈ colexSimplexFinset d N} :=
  toColex.subtypeEquiv fun _ ↦ mem_colexSimplexFinset_iff.symm

/-- Defining subtype-equivalence formula for `MultiIndex.degreeLeEquivColexSubtype`. -/
theorem degreeLeEquivColexSubtype_def (d N : ℕ) :
    degreeLeEquivColexSubtype d N =
      toColex.subtypeEquiv fun _ ↦ mem_colexSimplexFinset_iff.symm := rfl

/-- Forward underlying colexicographical element of `MultiIndex.degreeLeEquivColexSubtype`. -/
@[simp, grind =]
theorem val_degreeLeEquivColexSubtype_apply (d N : ℕ) (ℓ : DegreeLeIndex d N) :
    (degreeLeEquivColexSubtype d N ℓ).val = toColex ℓ.val := rfl

/-- Inverse underlying multi-index of `MultiIndex.degreeLeEquivColexSubtype`. -/
@[simp, grind =]
theorem val_degreeLeEquivColexSubtype_symm_apply (d N : ℕ)
    (x : {x : Colex (MultiIndex d) // x ∈ colexSimplexFinset d N}) :
    ((degreeLeEquivColexSubtype d N).symm x).val = ofColex x.val := rfl

end ColexOrder

noncomputable section ColexSimplexRanking

/-- Canonical order isomorphism from `{x : Colex (MultiIndex d) // x ∈ colexSimplexFinset d N}`
onto `Fin (Nat.choose (N + d) d)`. -/
def colexRankOrderIso (d N : ℕ) :
    {x : Colex (MultiIndex d) // x ∈ colexSimplexFinset d N} ≃o Fin (Nat.choose (N + d) d) :=
  ((colexSimplexFinset d N).orderIsoOfFin (card_colexSimplexFinset d N)).symm

/-- Defining formula for `MultiIndex.colexRankOrderIso`. -/
theorem colexRankOrderIso_def (d N : ℕ) :
    colexRankOrderIso d N =
      ((colexSimplexFinset d N).orderIsoOfFin (card_colexSimplexFinset d N)).symm := rfl

/-- Canonical colexicographical ranking bijection $\ell_N^d : I_N^d \simeq
\mathrm{Fin}\binom{N + d}{d}$ between bounded-degree multi-indices and linear basis indices. -/
def colexRankEquiv (d N : ℕ) : DegreeLeIndex d N ≃ Fin (Nat.choose (N + d) d) :=
  (degreeLeEquivColexSubtype d N).trans (colexRankOrderIso d N).toEquiv

/-- Defining formula for `MultiIndex.colexRankEquiv`. -/
theorem colexRankEquiv_def (d N : ℕ) :
    colexRankEquiv d N =
      (degreeLeEquivColexSubtype d N).trans (colexRankOrderIso d N).toEquiv := rfl

/-- The colexicographical linear index $\ell_N^d(\ell) \in \mathrm{Fin}\binom{N + d}{d}$ of a
bounded-degree multi-index $\ell \in I_N^d$. -/
def colexRank {d N : ℕ} (ℓ : DegreeLeIndex d N) : Fin (Nat.choose (N + d) d) :=
  colexRankEquiv d N ℓ

/-- Defining formula for `MultiIndex.colexRank`. -/
theorem colexRank_def {d N : ℕ} (ℓ : DegreeLeIndex d N) : colexRank ℓ = colexRankEquiv d N ℓ := rfl

/-- The inverse colexicographical unranking map sending $k \in \mathrm{Fin}\binom{N + d}{d}$ to its
unique multi-index $(\ell_N^d)^{-1}(k) \in I_N^d$. -/
def colexUnrank (d N : ℕ) (k : Fin (Nat.choose (N + d) d)) : DegreeLeIndex d N :=
  (colexRankEquiv d N).symm k

/-- Defining formula for `MultiIndex.colexUnrank`. -/
theorem colexUnrank_def (d N : ℕ) (k : Fin (Nat.choose (N + d) d)) :
    colexUnrank d N k = (colexRankEquiv d N).symm k := rfl

/-- Forward evaluation of `MultiIndex.colexRankOrderIso` in terms of `MultiIndex.colexRank` and
`MultiIndex.degreeLeEquivColexSubtype`. -/
@[simp, grind =]
theorem colexRankOrderIso_apply (d N : ℕ)
    (x : {x : Colex (MultiIndex d) // x ∈ colexSimplexFinset d N}) :
    colexRankOrderIso d N x = colexRank ((degreeLeEquivColexSubtype d N).symm x) := by
  rw [colexRank_def, colexRankEquiv_def, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- Inverse evaluation of `MultiIndex.colexRankOrderIso` in terms of `MultiIndex.colexUnrank` and
`MultiIndex.degreeLeEquivColexSubtype`. -/
@[simp, grind =]
theorem colexRankOrderIso_symm_apply (d N : ℕ) (k : Fin (Nat.choose (N + d) d)) :
    (colexRankOrderIso d N).symm k = degreeLeEquivColexSubtype d N (colexUnrank d N k) := by
  rw [colexUnrank_def, colexRankEquiv_def, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rfl

/-- Forward evaluation of `MultiIndex.colexRankEquiv` equals `MultiIndex.colexRank`. -/
@[simp, grind =]
theorem colexRankEquiv_apply {d N : ℕ} (ℓ : DegreeLeIndex d N) :
    colexRankEquiv d N ℓ = colexRank ℓ := rfl

/-- Inverse evaluation of `MultiIndex.colexRankEquiv` equals `MultiIndex.colexUnrank`. -/
@[simp, grind =]
theorem colexRankEquiv_symm_apply (d N : ℕ) (k : Fin (Nat.choose (N + d) d)) :
    (colexRankEquiv d N).symm k = colexUnrank d N k := rfl

/-- Left-inverse identity `colexUnrank d N (colexRank ℓ) = ℓ`. -/
@[simp, grind =]
theorem colexUnrank_colexRank {d N : ℕ} (ℓ : DegreeLeIndex d N) :
    colexUnrank d N (colexRank ℓ) = ℓ :=
  (colexRankEquiv d N).symm_apply_apply ℓ

/-- Right-inverse identity `colexRank (colexUnrank d N k) = k`. -/
@[simp, grind =]
theorem colexRank_colexUnrank (d N : ℕ) (k : Fin (Nat.choose (N + d) d)) :
    colexRank (colexUnrank d N k) = k :=
  (colexRankEquiv d N).apply_symm_apply k

/-- Strict order-preservation of `MultiIndex.colexRank`: $\ell_N^d(\ell) < \ell_N^d(m)$ if and only
if $\ell <_{\mathrm{colex}} m$. -/
@[simp, grind =]
theorem colexRank_lt_colexRank_iff {d N : ℕ} {ℓ m : DegreeLeIndex d N} :
    colexRank ℓ < colexRank m ↔ toColex ℓ.val < toColex m.val := by
  rw [colexRank_def, colexRank_def, colexRankEquiv_def]
  exact (colexRankOrderIso d N).lt_iff_lt

/-- Weak order-preservation of `MultiIndex.colexRank`: $\ell_N^d(\ell) \le \ell_N^d(m)$ if and only
if $\ell \le_{\mathrm{colex}} m$. -/
@[simp, grind =]
theorem colexRank_le_colexRank_iff {d N : ℕ} {ℓ m : DegreeLeIndex d N} :
    colexRank ℓ ≤ colexRank m ↔ toColex ℓ.val ≤ toColex m.val := by
  rw [colexRank_def, colexRank_def, colexRankEquiv_def]
  exact (colexRankOrderIso d N).le_iff_le

private lemma val_orderIsoOfFin_symm_eq_card_attach {α : Type*} [LinearOrder α] (s : Finset α)
    {k : ℕ} (h : s.card = k) (x : s) :
    ((s.orderIsoOfFin h).symm x).val = (s.attach.filter (· < x)).card := by
  let e := s.orderIsoOfFin h
  let i := e.symm x
  have hx : e i = x := e.apply_symm_apply x
  have hbij : (Iio i).map e.toEquiv.toEmbedding = s.attach.filter (· < x) := by
    ext y
    simp only [mem_map, Equiv.toEmbedding_apply, OrderIso.coe_toEquiv, mem_Iio,
      mem_filter, mem_attach, true_and]
    refine ⟨fun ⟨j, hj, hjy⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rw [← hjy, ← hx]
      exact e.strictMono hj
    · exact e.symm.strictMono hy
  rw [← Fin.card_Iio i, ← hbij, card_map]

/-- Predecessor-counting formula for `MultiIndex.colexRank`: the numerical rank
$(\ell_N^d(\ell)).\mathrm{val}$ equals the number of multi-indices $m \in I_N^d$ strictly preceding
$\ell$ in the colexicographical order (tested via `MultiIndex.colexLtBool`). -/
theorem val_colexRank_eq_card_filter {d N : ℕ} (ℓ : DegreeLeIndex d N) :
    (colexRank ℓ).val =
      ((degreeLeFinset d N).filter (fun m ↦ colexLtBool m ℓ.val = true)).card := by
  have hcard := val_orderIsoOfFin_symm_eq_card_attach (colexSimplexFinset d N)
    (card_colexSimplexFinset d N) (degreeLeEquivColexSubtype d N ℓ)
  have hr : (colexRank ℓ).val =
      (((colexSimplexFinset d N).orderIsoOfFin (card_colexSimplexFinset d N)).symm
        (degreeLeEquivColexSubtype d N ℓ)).val := rfl
  rw [hr, hcard]
  refine card_bij (fun x _ ↦ ofColex x.val) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_colexSimplexFinset_iff.mp x.property, colexLtBool_eq_true_iff.mpr hx.2⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext (ofColex_inj.mp h)
  · intro m hm
    rw [mem_filter, colexLtBool_eq_true_iff] at hm
    refine ⟨degreeLeEquivColexSubtype d N ⟨m, hm.1⟩, ?_, rfl⟩
    rw [mem_filter]
    exact ⟨mem_attach _ _, hm.2⟩

/-- The zero multi-index `MultiIndex.zeroDegreeLe d N` has numerical colexicographical rank $0$. -/
@[grind =]
theorem val_colexRank_zeroDegreeLe (d N : ℕ) :
    (colexRank (zeroDegreeLe d N)).val = 0 := by
  rw [val_colexRank_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
  intro m _
  rw [colexLtBool_eq_true_iff, coe_zeroDegreeLe]
  exact not_lt_of_ge (toColex_zero_le m)

/-- In `Fin (Nat.choose (N + d) d)`, the colexicographical rank of `MultiIndex.zeroDegreeLe d N` is
`⟨0, _⟩`. -/
@[simp, grind =]
theorem colexRank_zeroDegreeLe (d N : ℕ) :
    colexRank (zeroDegreeLe d N) = ⟨0, Nat.choose_pos (Nat.le_add_left d N)⟩ :=
  Fin.ext (val_colexRank_zeroDegreeLe d N)

/-- Unranking index $0$ recovers `MultiIndex.zeroDegreeLe d N`. -/
@[simp, grind =]
theorem colexUnrank_zero (d N : ℕ) :
    colexUnrank d N ⟨0, Nat.choose_pos (Nat.le_add_left d N)⟩ = zeroDegreeLe d N := by
  rw [← colexRank_zeroDegreeLe d N, colexUnrank_colexRank]

/-- Dimension-stepping rank invariance: appending $0$ in the final coordinate maps any
$\ell \in I_N^d$ to `MultiIndex.snocZeroIndex ℓ` in $I_N^{d+1}$ with the exact same numerical
colexicographical rank $\ell_N^{d+1}(\ell, 0) = \ell_N^d(\ell)$. -/
@[simp, grind =]
theorem val_colexRank_snocZeroIndex {d N : ℕ} (ℓ : DegreeLeIndex d N) :
    (colexRank (snocZeroIndex ℓ)).val = (colexRank ℓ).val := by
  rw [val_colexRank_eq_card_filter, val_colexRank_eq_card_filter]
  have himg : (degreeLeFinset (d + 1) N).filter (fun α ↦ colexLtBool α (snocZero ℓ.val) = true) =
      ((degreeLeFinset d N).filter (fun m ↦ colexLtBool m ℓ.val = true)).map
        ⟨snocZero, snocZero_injective⟩ := by
    ext α
    simp only [mem_filter, mem_map, Function.Embedding.coeFn_mk,
      colexLtBool_eq_true_iff, lt_toColex_snocZero_iff]
    constructor
    · rintro ⟨hdeg, hlast, hlt⟩
      have hsnoc := snocZero_init_of_last_eq_zero hlast
      refine ⟨Fin.init α, ⟨?_, hlt⟩, hsnoc⟩
      exact snocZero_mem_degreeLeFinset_iff.mp (hsnoc.symm ▸ hdeg)
    · rintro ⟨m, ⟨hm, hlt⟩, rfl⟩
      refine ⟨snocZero_mem_degreeLeFinset_iff.mpr hm, snocZero_apply_last m, ?_⟩
      have hinit : Fin.init (snocZero m) = m := by
        ext k
        simp [Fin.init]
      rwa [hinit]
  rw [coe_snocZeroIndex, himg, card_map]

/-- Initial-segment characterization of zero-extended modes in $I_N^{d+1}$: an element
$\alpha \in I_N^{d+1}$ has numerical colexicographical rank strictly below $\binom{N + d}{d}$ if
and only if its last coordinate $\alpha_d$ vanishes. -/
theorem val_colexRank_lt_choose_iff_last_eq_zero {d N : ℕ} (α : DegreeLeIndex (d + 1) N) :
    (colexRank α).val < Nat.choose (N + d) d ↔ α.val (Fin.last d) = 0 := by
  constructor
  · intro hlt
    by_contra hne
    have hpos : 0 < α.val (Fin.last d) := Nat.pos_of_ne_zero hne
    have hsub : ((degreeLeFinset d N).map ⟨snocZero, snocZero_injective⟩) ⊆
        (degreeLeFinset (d + 1) N).filter (fun β ↦ colexLtBool β α.val = true) := by
      intro β hβ
      rcases mem_map.mp hβ with ⟨m, hm, rfl⟩
      rw [mem_filter, colexLtBool_eq_true_iff]
      exact ⟨snocZero_mem_degreeLeFinset_iff.mpr hm, toColex_snocZero_lt_of_last_pos hpos⟩
    have hcard := card_le_card hsub
    rw [card_map, card_degreeLeFinset_eq_choose, ← val_colexRank_eq_card_filter] at hcard
    exact not_lt_of_ge hcard hlt
  · intro hlast
    have hsnoc := snocZero_init_of_last_eq_zero hlast
    have hmem : Fin.init α.val ∈ degreeLeFinset d N :=
      snocZero_mem_degreeLeFinset_iff.mp (hsnoc.symm ▸ α.property)
    have hα : α = snocZeroIndex ⟨Fin.init α.val, hmem⟩ := Subtype.ext hsnoc.symm
    rw [hα, val_colexRank_snocZeroIndex]
    exact (colexRank ⟨Fin.init α.val, hmem⟩).isLt

/-- Unranking characterization of the initial segment $\{0, \dots, \binom{N + d}{d} - 1\}$ in
$I_N^{d+1}$: for any $k \in \mathrm{Fin}\binom{N + (d + 1)}{d + 1}$, the unranked multi-index has
last coordinate $0$ if and only if $k < \binom{N + d}{d}$. -/
theorem colexUnrank_lt_choose_iff_last_eq_zero {d N : ℕ}
    (k : Fin (Nat.choose (N + (d + 1)) (d + 1))) :
    k.val < Nat.choose (N + d) d ↔ (colexUnrank (d + 1) N k).val (Fin.last d) = 0 := by
  have hk := val_colexRank_lt_choose_iff_last_eq_zero (colexUnrank (d + 1) N k)
  rwa [colexRank_colexUnrank] at hk

/-- For any index $k \in \mathrm{Fin}\binom{N + d}{d}$ with
$k < \binom{N + (d + 1)}{d + 1}$, unranking $k$ in dimension $d + 1$ equals the zero-extension of
unranking $k$ in dimension $d$. -/
theorem colexUnrank_eq_snocZeroIndex_of_lt {d N : ℕ} (k : Fin (Nat.choose (N + d) d))
    (hk : k.val < Nat.choose (N + (d + 1)) (d + 1)) :
    colexUnrank (d + 1) N ⟨k.val, hk⟩ = snocZeroIndex (colexUnrank d N k) := by
  apply (colexRankEquiv (d + 1) N).injective
  ext
  simp [val_colexRank_snocZeroIndex]

private lemma val_colexRank_fin_two_pair :
    (colexRank (snocZeroIndex ⟨Pi.single (0 : Fin 1) 1,
      single_mem_degreeLeFinset (0 : Fin 1) le_rfl⟩)).val = 1 ∧
    (colexRank ⟨Pi.single (Fin.last 1) 1, single_mem_degreeLeFinset (Fin.last 1) le_rfl⟩).val =
      2 := by
  have hr01 : (colexRank (zeroDegreeLe 2 1)).val <
      (colexRank (snocZeroIndex ⟨Pi.single (0 : Fin 1) 1,
        single_mem_degreeLeFinset (0 : Fin 1) le_rfl⟩)).val :=
    colexRank_lt_colexRank_iff.mpr (colexLtBool_eq_true_iff.mp rfl)
  have hr12 : (colexRank (snocZeroIndex ⟨Pi.single (0 : Fin 1) 1,
        single_mem_degreeLeFinset (0 : Fin 1) le_rfl⟩)).val <
      (colexRank ⟨Pi.single (Fin.last 1) 1, single_mem_degreeLeFinset (Fin.last 1) le_rfl⟩).val :=
    colexRank_lt_colexRank_iff.mpr (colexLtBool_eq_true_iff.mp rfl)
  have hv0 : (colexRank (zeroDegreeLe 2 1)).val = 0 := val_colexRank_zeroDegreeLe 2 1
  have hchoose : Nat.choose (1 + 2) 2 = 3 := by decide
  have hlt3 : (colexRank ⟨Pi.single (Fin.last 1) 1,
      single_mem_degreeLeFinset (Fin.last 1) le_rfl⟩).val < 3 :=
    (colexRank ⟨Pi.single (Fin.last 1) 1,
      single_mem_degreeLeFinset (Fin.last 1) le_rfl⟩).isLt.trans_eq hchoose
  exact ⟨by omega, by omega⟩

/-- Concrete witness on $I_1^2$: $(1, 0)$ has colexicographical rank $1$. -/
theorem val_colexRank_fin_two_one_zero :
    (colexRank (snocZeroIndex ⟨Pi.single (0 : Fin 1) 1,
      single_mem_degreeLeFinset (0 : Fin 1) le_rfl⟩)).val = 1 :=
  val_colexRank_fin_two_pair.1

/-- Concrete witness on $I_1^2$: $(0, 1)$ has colexicographical rank $2$. -/
theorem val_colexRank_fin_two_zero_one :
    (colexRank ⟨Pi.single (Fin.last 1) 1, single_mem_degreeLeFinset (Fin.last 1) le_rfl⟩).val =
      2 :=
  val_colexRank_fin_two_pair.2

end ColexSimplexRanking

end MultiIndex
